use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const REACTANTS: [[u8; 3]; 7] = [
    [0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1],
];
const PRODUCTS: [[u8; 3]; 8] = [
    [0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1], [1, 1, 1],
];

#[derive(Clone, Copy)]
struct Rxn {
    r: [u8; 3],
    p: [u8; 3],
    n: [i8; 3],
    u: [f64; 21],
}

fn build_rxns() -> Vec<Rxn> {
    let idx_map = |sp: usize, r: [u8; 3]| -> usize {
        match sp {
            0 => match r {
                [0,0,0]=>0, [0,1,0]=>1, [0,0,1]=>2, [0,1,1]=>3, [1,0,0]=>4, [1,1,0]=>5, [1,0,1]=>6, _=>unreachable!(),
            },
            1 => match r {
                [0,0,0]=>7, [1,0,0]=>8, [0,0,1]=>9, [1,0,1]=>10, [0,1,0]=>11, [1,1,0]=>12, [0,1,1]=>13, _=>unreachable!(),
            },
            2 => match r {
                [0,0,0]=>14, [1,0,0]=>15, [0,1,0]=>16, [1,1,0]=>17, [0,0,1]=>18, [1,0,1]=>19, [0,1,1]=>20, _=>unreachable!(),
            },
            _ => unreachable!(),
        }
    };
    let mut out = Vec::with_capacity(49);
    for &r in &REACTANTS {
        for &p in &PRODUCTS {
            if p == r { continue; }
            let n = [p[0] as i8 - r[0] as i8, p[1] as i8 - r[1] as i8, p[2] as i8 - r[2] as i8];
            let mut u = [0.0; 21];
            for sp in 0..3 { if n[sp] != 0 { u[idx_map(sp, r)] = 1.0; } }
            out.push(Rxn { r, p, n, u });
        }
    }
    out
}

fn fmt_complex(c: [u8; 3]) -> String {
    let names = ["X1", "X2", "X3"];
    let parts: Vec<&str> = (0..3).filter(|&i| c[i] == 1).map(|i| names[i]).collect();
    if parts.is_empty() { "0".to_string() } else { parts.join("+") }
}
fn fmt_rxn(r: &Rxn) -> String { format!("{} -> {}", fmt_complex(r.r), fmt_complex(r.p)) }

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn next_f64(&mut self) -> f64 { (self.next_u64() >> 11) as f64 * (1.0 / (1u64 << 53) as f64) }
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 { lo + (hi - lo) * self.next_f64() }
    fn usize_below(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

const PERMS: [[usize; 3]; 6] = [
    [0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0],
];

fn complex_to_r_idx(c: [u8; 3]) -> usize {
    match c {
        [0,0,0]=>0, [1,0,0]=>1, [0,1,0]=>2, [0,0,1]=>3, [1,1,0]=>4, [1,0,1]=>5, [0,1,1]=>6, _=>unreachable!(),
    }
}

fn build_perm_table(rxns: &[Rxn]) -> [[usize; 49]; 6] {
    let mut tab = [[0usize; 49]; 6];
    for pi in 0..6 {
        let perm = PERMS[pi];
        for j in 0..49 {
            let pr = [rxns[j].r[perm[0]], rxns[j].r[perm[1]], rxns[j].r[perm[2]]];
            let pp = [rxns[j].p[perm[0]], rxns[j].p[perm[1]], rxns[j].p[perm[2]]];
            for k in 0..49 {
                if rxns[k].r == pr && rxns[k].p == pp { tab[pi][j] = k; break; }
            }
        }
    }
    tab
}

#[inline]
fn eval_point(p: &[f64; 21], z: f64) -> Option<(f64, f64, f64)> {
    let (b10, b12, b13, b123, a11, a112, a113) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let (b20, b21, b23, b213, a22, a212, a223) = (p[7], p[8], p[9], p[10], p[11], p[12], p[13]);
    let (b30, b31, b32, b312, a33, a313, a323) = (p[14], p[15], p[16], p[17], p[18], p[19], p[20]);

    let a2 = -((a22 + a223 * z) * a112 + a212 * (b12 + b123 * z));
    let b2_pos = (b20 + b23 * z) * a112 + (b21 + b213 * z) * (b12 + b123 * z);
    let b2_neg = (a22 + a223 * z) * (a11 + a113 * z) + a212 * (b10 + b13 * z);
    let b2 = b2_pos - b2_neg;
    let c2 = (b20 + b23 * z) * (a11 + a113 * z) + (b21 + b213 * z) * (b10 + b13 * z);

    let y = if a2 < -1e-28 {
        if c2 <= 1e-28 { return None; }
        let disc = b2 * b2 - 4.0 * a2 * c2;
        if !(disc >= 0.0 && disc.is_finite()) { return None; }
        let sq = disc.sqrt();
        if b2 >= 0.0 { (b2 + sq) / (-2.0 * a2) } else { 2.0 * c2 / (-b2 + sq) }
    } else if a2 == 0.0 {
        if b2 >= -1e-11 * (b2_pos + b2_neg) || c2 <= 1e-28 { return None; }
        -c2 / b2
    } else {
        return None;
    };
    if !(y > 0.0 && y.is_finite()) { return None; }
    let d1 = a11 + a112 * y + a113 * z;
    if d1 <= 1e-28 { return None; }
    let x = (b10 + b12 * y + b13 * z + b123 * y * z) / d1;
    if !(x > 0.0 && x.is_finite()) { return None; }

    let f2_pos = b20 + b21 * x + b23 * z + b213 * x * z;
    let f2_neg = (a22 + a212 * x + a223 * z) * y;
    if (f2_pos - f2_neg).abs() > 1e-6 * (f2_pos + f2_neg + 1e-30) { return None; }

    let pos = b30 + b31 * x + b32 * y + b312 * x * y;
    let neg = (a33 + a313 * x + a323 * y) * z;
    let denom = pos + neg;
    if denom <= 1e-30 { return None; }
    Some((x, y, (pos - neg) / denom))
}

#[inline]
fn eval_curve(p: &[f64; 21], zs: &[f64], buf: &mut [f64]) -> Option<(usize, f64, f64)> {
    let n = zs.len();
    for i in 0..n {
        let (_, _, hv) = eval_point(p, zs[i])?;
        buf[i] = hv;
    }
    let mut sc = 0usize;
    let mut prev = buf[0];
    for i in 1..n {
        let cur = buf[i];
        if prev * cur < 0.0 { sc += 1; }
        if cur != 0.0 { prev = cur; }
    }
    let mut m4 = -1e9f64;
    let mut m5 = -1e9f64;
    for &start in &[1.0f64, -1.0f64] {
        let (mut c0, mut c1, mut c2, mut c3, mut c4, mut c5) = (-1e9f64, -1e9, -1e9, -1e9, -1e9, -1e9);
        for i in 0..n {
            let v = start * buf[i];
            let nv = -v;
            if v > c0 { c0 = v; }
            let t1 = c0.min(nv); if t1 > c1 { c1 = t1; }
            let t2 = c1.min(v);  if t2 > c2 { c2 = t2; }
            let t3 = c2.min(nv); if t3 > c3 { c3 = t3; }
            let t4 = c3.min(v);  if t4 > c4 { c4 = t4; }
            let t5 = c4.min(nv); if t5 > c5 { c5 = t5; }
        }
        if c4 > m4 { m4 = c4; }
        if c5 > m5 { m5 = c5; }
    }
    Some((sc, m4, m5))
}

// Compute "non-monotone wiggle" score: even if there are only 2 or 3 roots, measure total variation / 4th oscillation!
// Actually: count number of local extrema of buf! For 5 roots, h(z) MUST have >= 4 local extrema!
#[inline]
fn count_extrema(buf: &[f64]) -> usize {
    let mut ext = 0usize;
    let mut dir = 0i8;
    for i in 1..buf.len() {
        let d = buf[i] - buf[i - 1];
        if d > 1e-7 {
            if dir == -1 { ext += 1; }
            dir = 1;
        } else if d < -1e-7 {
            if dir == 1 { ext += 1; }
            dir = -1;
        }
    }
    ext
}

fn verify_roots_strict(p: &[f64; 21], zs: &[f64]) -> Vec<(f64, f64, f64, f64)> {
    let (b10, b12, b13, b123, a11, a112, a113) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let (b20, b21, b23, b213, a22, a212, a223) = (p[7], p[8], p[9], p[10], p[11], p[12], p[13]);
    let (b30, b31, b32, b312, a33, a313, a323) = (p[14], p[15], p[16], p[17], p[18], p[19], p[20]);

    let mut hvals = Vec::with_capacity(zs.len());
    for &z in zs {
        match eval_point(p, z) {
            Some((_, _, h)) => hvals.push(h),
            None => return vec![],
        }
    }
    let mut roots = Vec::new();
    for i in 0..zs.len() - 1 {
        if hvals[i] * hvals[i + 1] < 0.0 {
            let (mut lo, mut hi, mut hlo) = (zs[i], zs[i + 1], hvals[i]);
            let mut ok = true;
            for _ in 0..60 {
                let mid = (lo * hi).sqrt();
                if let Some((_, _, hm)) = eval_point(p, mid) {
                    if hlo * hm <= 0.0 { hi = mid; } else { lo = mid; hlo = hm; }
                } else { ok = false; break; }
            }
            if !ok { continue; }
            let zr = (lo * hi).sqrt();
            if let Some((xr, yr, hr)) = eval_point(p, zr) {
                if hr.abs() > 1e-7 { continue; }
                let f1p = b10 + b12 * yr + b13 * zr + b123 * yr * zr;
                let f1n = (a11 + a112 * yr + a113 * zr) * xr;
                let f2p = b20 + b21 * xr + b23 * zr + b213 * xr * zr;
                let f2n = (a22 + a212 * xr + a223 * zr) * yr;
                let f3p = b30 + b31 * xr + b32 * yr + b312 * xr * yr;
                let f3n = (a33 + a313 * xr + a323 * yr) * zr;
                if (f1p - f1n).abs() > 1e-7 * (f1p + f1n + 1e-30) { continue; }
                if (f2p - f2n).abs() > 1e-7 * (f2p + f2n + 1e-30) { continue; }
                if (f3p - f3n).abs() > 1e-7 * (f3p + f3n + 1e-30) { continue; }
                let j00 = -a11 - a112 * yr - a113 * zr;
                let j01 = b12 + b123 * zr - a112 * xr;
                let j02 = b13 + b123 * yr - a113 * xr;
                let j10 = b21 + b213 * zr - a212 * yr;
                let j11 = -a22 - a212 * xr - a223 * zr;
                let j12 = b23 + b213 * xr - a223 * yr;
                let j20 = b31 + b312 * yr - a313 * zr;
                let j21 = b32 + b312 * xr - a323 * zr;
                let j22 = -a33 - a313 * xr - a323 * yr;
                let det = j00 * (j11 * j22 - j12 * j21) - j01 * (j10 * j22 - j12 * j20) + j02 * (j10 * j21 - j11 * j20);
                if det.abs() > 0.0 && det.is_finite() { roots.push((xr, yr, zr, det)); }
            }
        }
    }
    if roots.len() >= 2 {
        for i in 0..roots.len() - 1 {
            if roots[i].3 * roots[i + 1].3 >= 0.0 { return vec![]; }
        }
    }
    roots
}

#[inline]
fn build_p(rxns: &[Rxn], net: &[usize], k: &[f64]) -> [f64; 21] {
    let mut p = [0.0f64; 21];
    for (idx, &rj) in net.iter().enumerate() {
        let kv = k[idx];
        let u = &rxns[rj].u;
        for t in 0..21 { p[t] += kv * u[t]; }
    }
    p
}

fn nelder_mead(
    rxns: &[Rxn], net: &[usize], init_lk: &[f64], zs: &[f64], target_5: bool, max_iter: usize
) -> (f64, Vec<f64>) {
    let m = net.len();
    let d = m - 1;
    let mut buf = vec![0.0; zs.len()];
    let eval_lk = |x: &[f64], buf: &mut [f64]| -> f64 {
        let mut k = vec![1.0; m];
        for i in 0..d {
            if x[i].abs() > 18.0 { return 10.0 + x[i].abs(); }
            k[i + 1] = x[i].exp();
        }
        let p = build_p(rxns, net, &k);
        match eval_curve(&p, zs, buf) {
            Some((_, m4, m5)) => if target_5 { -m5 } else { -m4 },
            None => 10.0,
        }
    };
    let mut simp: Vec<(f64, Vec<f64>)> = Vec::with_capacity(d + 1);
    let x0: Vec<f64> = init_lk[1..m].iter().map(|v| (v - init_lk[0]).clamp(-15.0, 15.0)).collect();
    simp.push((eval_lk(&x0, &mut buf), x0.clone()));
    for i in 0..d {
        let mut xi = x0.clone();
        xi[i] += 1.2;
        simp.push((eval_lk(&xi, &mut buf), xi));
    }
    for _ in 0..max_iter {
        simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        if simp[0].0 < -0.05 { break; }
        let mut c = vec![0.0; d];
        for j in 0..d { for i in 0..d { c[i] += simp[j].1[i]; } }
        for i in 0..d { c[i] /= d as f64; }
        let worst = &simp[d].1;
        let xr: Vec<f64> = (0..d).map(|i| c[i] + (c[i] - worst[i])).collect();
        let fr = eval_lk(&xr, &mut buf);
        if fr < simp[d - 1].0 && fr >= simp[0].0 {
            simp[d] = (fr, xr);
        } else if fr < simp[0].0 {
            let xe: Vec<f64> = (0..d).map(|i| c[i] + 2.0 * (xr[i] - c[i])).collect();
            let fe = eval_lk(&xe, &mut buf);
            simp[d] = if fe < fr { (fe, xe) } else { (fr, xr) };
        } else {
            let xc: Vec<f64> = (0..d).map(|i| c[i] + 0.5 * (worst[i] - c[i])).collect();
            let fc = eval_lk(&xc, &mut buf);
            if fc < simp[d].0 {
                simp[d] = (fc, xc);
            } else {
                let bx = simp[0].1.clone();
                for j in 1..=d {
                    let xn: Vec<f64> = (0..d).map(|i| bx[i] + 0.5 * (simp[j].1[i] - bx[i])).collect();
                    simp[j] = (eval_lk(&xn, &mut buf), xn);
                }
            }
        }
    }
    simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
    let mut full_k = vec![1.0; m];
    for i in 0..d { full_k[i + 1] = simp[0].1[i].exp(); }
    (-simp[0].0, full_k)
}

fn check_basic_signs(rxns: &[Rxn], net: &[usize]) -> bool {
    let mut pos = [false; 3];
    let mut neg = [false; 3];
    for &rj in net {
        for sp in 0..3 {
            if rxns[rj].n[sp] > 0 { pos[sp] = true; }
            if rxns[rj].n[sp] < 0 { neg[sp] = true; }
        }
    }
    pos[0] && pos[1] && pos[2] && neg[0] && neg[1] && neg[2]
}

fn find_good_perm(rxns: &[Rxn], perm_tab: &[[usize; 49]; 6], net: &[usize]) -> Option<usize> {
    let ones = vec![1.0; net.len()];
    let test_zs = [0.01, 1.0, 100.0];
    let mut buf = [0.0; 3];
    for pi in 0..6 {
        let pnet: Vec<usize> = net.iter().map(|&j| perm_tab[pi][j]).collect();
        let p = build_p(rxns, &pnet, &ones);
        if eval_curve(&p, &test_zs, &mut buf).is_some() { return Some(pi); }
    }
    None
}

fn main() {
    let t0 = Instant::now();
    let rxns = Arc::new(build_rxns());
    let perm_tab = Arc::new(build_perm_table(&rxns));

    // PHASE 1: ALL 96,004 canonical 7-distinct-reactant (3,7,3) networks with extrema>=3 trigger + deep 5-root search!
    let mut nets: Vec<[usize; 7]> = Vec::new();
    for c0 in 0..7usize {
        for c1 in 0..7usize {
            for c2 in 0..7usize {
                for c3 in 0..7usize {
                    for c4 in 0..7usize {
                        for c5 in 0..7usize {
                            for c6 in 0..7usize {
                                let net = [c0, 7+c1, 14+c2, 21+c3, 28+c4, 35+c5, 42+c6];
                                if !check_basic_signs(&rxns, &net) { continue; }
                                let mut is_canon = true;
                                for pi in 1..6 {
                                    let mut pnet = [0usize; 7];
                                    for r in 0..7 {
                                        let rj = perm_tab[pi][net[r]];
                                        pnet[complex_to_r_idx(rxns[rj].r)] = rj;
                                    }
                                    if pnet < net { is_canon = false; break; }
                                }
                                if is_canon { nets.push(net); }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("Loaded {} canonical 7-distinct-reactant (3,7,3) nets.", nets.len());
    let nets = Arc::new(nets);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let n_ext3 = Arc::new(AtomicUsize::new(0));
    let n_ge4 = Arc::new(AtomicUsize::new(0));
    let n_ge5 = Arc::new(AtomicUsize::new(0));
    let lock = Arc::new(Mutex::new(()));
    let zs_c: Arc<Vec<f64>> = Arc::new((0..160).map(|i| 10f64.powf(-7.0 + 14.0 * (i as f64) / 159.0)).collect());
    let zs_f: Arc<Vec<f64>> = Arc::new((0..900).map(|i| 10f64.powf(-8.0 + 16.0 * (i as f64) / 899.0)).collect());

    let mut handles = Vec::new();
    for tid in 0..10usize {
        let rxns = Arc::clone(&rxns);
        let perm_tab = Arc::clone(&perm_tab);
        let nets = Arc::clone(&nets);
        let next_idx = Arc::clone(&next_idx);
        let n_ext3 = Arc::clone(&n_ext3);
        let n_ge4 = Arc::clone(&n_ge4);
        let n_ge5 = Arc::clone(&n_ge5);
        let lock = Arc::clone(&lock);
        let zs_c = Arc::clone(&zs_c);
        let zs_f = Arc::clone(&zs_f);

        handles.push(thread::spawn(move || {
            let mut rng = Rng(0xDEADBEEFCAFE1234u64 ^ ((tid as u64 + 1) * 0x9E3779B97F4A7C15));
            let mut buf_c = vec![0.0f64; zs_c.len()];
            loop {
                let start = next_idx.fetch_add(128, Ordering::Relaxed);
                if start >= nets.len() { break; }
                let end = (start + 128).min(nets.len());
                for idx in start..end {
                    let net = nets[idx];
                    let Some(pi) = find_good_perm(&rxns, &perm_tab, &net) else { continue; };
                    let pnet: [usize; 7] = [
                        perm_tab[pi][net[0]], perm_tab[pi][net[1]], perm_tab[pi][net[2]],
                        perm_tab[pi][net[3]], perm_tab[pi][net[4]], perm_tab[pi][net[5]], perm_tab[pi][net[6]],
                    ];
                    let mut best_ext = 0usize;
                    let mut best_sc = 0usize;
                    let mut best_m4 = -1e9f64;
                    let mut best_lk = [0.0f64; 7];
                    for _ in 0..100 {
                        let mut k = [1.0f64; 7];
                        let mut lk = [0.0f64; 7];
                        for j in 1..7 {
                            let lv = rng.uniform(-10.0, 10.0);
                            lk[j] = lv; k[j] = lv.exp();
                        }
                        let p = build_p(&rxns, &pnet, &k);
                        if let Some((sc, m4, _)) = eval_curve(&p, &zs_c, &mut buf_c) {
                            let ext = count_extrema(&buf_c);
                            if sc > best_sc || (sc == best_sc && (ext > best_ext || (ext == best_ext && m4 > best_m4))) {
                                best_sc = sc; best_ext = ext; best_m4 = m4; best_lk = lk;
                            }
                        }
                    }
                    // Trigger deep optimization whenever >=3 local extrema OR >=3 roots!
                    if best_ext >= 3 || best_sc >= 3 {
                        n_ext3.fetch_add(1, Ordering::Relaxed);
                        let (m4_o, k4) = nelder_mead(&rxns, &pnet, &best_lk, &zs_c, false, 600);
                        if m4_o > 1e-4 {
                            let p4 = build_p(&rxns, &pnet, &k4);
                            let r4 = verify_roots_strict(&p4, &zs_f);
                            if r4.len() >= 4 {
                                let c4 = n_ge4.fetch_add(1, Ordering::Relaxed) + 1;
                                // Throw 8 restarts at 5 roots!
                                let lk4: Vec<f64> = k4.iter().map(|v| v.ln()).collect();
                                let mut got5 = false;
                                for rt in 0..8 {
                                    let mut slk = lk4.clone();
                                    if rt > 0 { for j in 1..7 { slk[j] += rng.uniform(-2.0, 2.0); } }
                                    let (m5_o, k5_o) = nelder_mead(&rxns, &pnet, &slk, &zs_f, true, 1200);
                                    if m5_o > 1e-4 {
                                        let p5 = build_p(&rxns, &pnet, &k5_o);
                                        let r5 = verify_roots_strict(&p5, &zs_f);
                                        if r5.len() >= 5 {
                                            got5 = true;
                                            let c5 = n_ge5.fetch_add(1, Ordering::Relaxed) + 1;
                                            let _g = lock.lock().unwrap();
                                            println!("!!! HOLY GRAIL (3,7,3) 5-ROOT HIT #{} (m5={:.4e}) !!!", c5, m5_o);
                                            for (ir, &rj) in pnet.iter().enumerate() {
                                                println!("    [{:2}] {:22} k={:.8e}", rj, fmt_rxn(&rxns[rj]), k5_o[ir]);
                                            }
                                            for (ri, &(x,y,z,d)) in r5.iter().enumerate() {
                                                println!("    root {}: ({:.5e},{:.5e},{:.5e}) det={:+.3e}", ri+1, x, y, z, d);
                                            }
                                            break;
                                        }
                                    }
                                }
                                if !got5 && c4 <= 5 {
                                    let _g = lock.lock().unwrap();
                                    println!("  (3,7,3) 7-dist 4-root #{}: m4={:.3e} net={:?}", c4, m4_o, pnet);
                                }
                            }
                        }
                    }
                }
            }
        }));
    }
    for h in handles { h.join().unwrap(); }
    println!(
        "PHASE 1 DONE ({:.2}s): ext>=3/sc>=3: {}, STRICT>=4: {}, STRICT>=5: {}",
        t0.elapsed().as_secs_f64(),
        n_ext3.load(Ordering::Relaxed),
        n_ge4.load(Ordering::Relaxed),
        n_ge5.load(Ordering::Relaxed)
    );
}
