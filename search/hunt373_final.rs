use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const REACTANTS: [[u8; 3]; 7] = [
    [0,0,0], [1,0,0], [0,1,0], [0,0,1], [1,1,0], [1,0,1], [0,1,1],
];
const PRODUCTS: [[u8; 3]; 8] = [
    [0,0,0], [1,0,0], [0,1,0], [0,0,1], [1,1,0], [1,0,1], [0,1,1], [1,1,1],
];

#[derive(Clone, Copy)]
struct Rxn { r: [u8; 3], p: [u8; 3], n: [i8; 3], u: [f64; 21] }

fn build_rxns() -> Vec<Rxn> {
    let idx_map = |sp: usize, r: [u8; 3]| -> usize {
        match sp {
            0 => match r { [0,0,0]=>0,[0,1,0]=>1,[0,0,1]=>2,[0,1,1]=>3,[1,0,0]=>4,[1,1,0]=>5,[1,0,1]=>6,_=>unreachable!() },
            1 => match r { [0,0,0]=>7,[1,0,0]=>8,[0,0,1]=>9,[1,0,1]=>10,[0,1,0]=>11,[1,1,0]=>12,[0,1,1]=>13,_=>unreachable!() },
            2 => match r { [0,0,0]=>14,[1,0,0]=>15,[0,1,0]=>16,[1,1,0]=>17,[0,0,1]=>18,[1,0,1]=>19,[0,1,1]=>20,_=>unreachable!() },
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
}

const PERMS: [[usize; 3]; 6] = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
fn complex_to_r_idx(c: [u8; 3]) -> usize {
    match c { [0,0,0]=>0,[1,0,0]=>1,[0,1,0]=>2,[0,0,1]=>3,[1,1,0]=>4,[1,0,1]=>5,[0,1,1]=>6,_=>unreachable!() }
}
fn build_perm_table(rxns: &[Rxn]) -> [[usize; 49]; 6] {
    let mut tab = [[0usize; 49]; 6];
    for pi in 0..6 {
        let perm = PERMS[pi];
        for j in 0..49 {
            let pr = [rxns[j].r[perm[0]], rxns[j].r[perm[1]], rxns[j].r[perm[2]]];
            let pp = [rxns[j].p[perm[0]], rxns[j].p[perm[1]], rxns[j].p[perm[2]]];
            for k in 0..49 { if rxns[k].r == pr && rxns[k].p == pp { tab[pi][j] = k; break; } }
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
    } else { return None; };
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
    for i in 0..n { buf[i] = eval_point(p, zs[i])?.2; }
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

// Fast resultant degree check (in z) to skip networks that CANNOT have 5 complex roots!
// Wait: Res_y(g2, g3) has degree at most 7 (up to 2 spurious roots from D1=0).
// If Res_y(g2, g3) has degree < 5, it can NEVER have 5 roots!
#[inline]
fn resultant_deg_ge_5(p: &[f64; 21]) -> bool {
    let (b10, b12, b13, b123, a11, a112, a113) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let (b20, b21, b23, b213, a22, a212, a223) = (p[7], p[8], p[9], p[10], p[11], p[12], p[13]);
    let (b30, b31, b32, b312, a33, a313, a323) = (p[14], p[15], p[16], p[17], p[18], p[19], p[20]);
    let a2 = [-(a22 * a112 + a212 * b12), -(a223 * a112 + a212 * b123)];
    let b2 = [
        b20 * a112 - a22 * a11 + b21 * b12 - a212 * b10,
        b23 * a112 - a223 * a11 - a22 * a113 + b213 * b12 + b21 * b123 - a212 * b13,
        -a223 * a113 + b213 * b123,
    ];
    let c2 = [
        b20 * a11 + b21 * b10,
        b23 * a11 + b20 * a113 + b213 * b10 + b21 * b13,
        b23 * a113 + b213 * b13,
    ];
    let a3 = [b32 * a112 + b312 * b12, -a323 * a112 + b312 * b123];
    let b3 = [
        b32 * a11 + b30 * a112 + b312 * b10 + b31 * b12,
        b32 * a113 - a323 * a11 - a33 * a112 + b312 * b13 + b31 * b123 - a313 * b12,
        -a323 * a113 - a313 * b123,
    ];
    let c3 = [
        b30 * a11 + b31 * b10,
        b30 * a113 - a33 * a11 + b31 * b13 - a313 * b10,
        -a33 * a113 - a313 * b13,
    ];
    // multiply polynomials in ascending powers
    let mul = |x: &[f64], y: &[f64]| -> Vec<f64> {
        let mut r = vec![0.0; x.len() + y.len() - 1];
        for i in 0..x.len() { for j in 0..y.len() { r[i + j] += x[i] * y[j]; } }
        r
    };
    let sub = |x: &[f64], y: &[f64]| -> Vec<f64> {
        let n = x.len().max(y.len());
        let mut r = vec![0.0; n];
        for i in 0..x.len() { r[i] += x[i]; }
        for i in 0..y.len() { r[i] -= y[i]; }
        r
    };
    let t1 = sub(&mul(&a2, &c3), &mul(&a3, &c2));
    let t2 = sub(&mul(&a2, &b3), &mul(&a3, &b2));
    let t3 = sub(&mul(&b2, &c3), &mul(&b3, &c2));
    let res = sub(&mul(&t1, &t1), &mul(&t2, &t3));
    let mx = res.iter().fold(0.0f64, |acc, &v| acc.max(v.abs()));
    if mx < 1e-25 { return false; }
    // Count effective degree (highest nonzero - lowest nonzero)
    let mut hi = 0usize;
    let mut lo = res.len();
    for (i, &v) in res.iter().enumerate() {
        if v.abs() > mx * 1e-11 {
            if lo == res.len() { lo = i; }
            hi = i;
        }
    }
    hi >= lo + 5
}

fn verify_roots_strict(p: &[f64; 21], zs: &[f64]) -> Vec<(f64, f64, f64, f64)> {
    let (b10, b12, b13, b123, a11, a112, a113) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let (b20, b21, b23, b213, a22, a212, a223) = (p[7], p[8], p[9], p[10], p[11], p[12], p[13]);
    let (b30, b31, b32, b312, a33, a313, a323) = (p[14], p[15], p[16], p[17], p[18], p[19], p[20]);
    let mut hvals = Vec::with_capacity(zs.len());
    for &z in zs {
        match eval_point(p, z) { Some((_, _, h)) => hvals.push(h), None => return vec![] }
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
        for i in 0..roots.len() - 1 { if roots[i].3 * roots[i + 1].3 >= 0.0 { return vec![]; } }
    }
    roots
}

#[inline]
fn build_p7(rxns: &[Rxn], net: &[usize; 7], k: &[f64; 7]) -> [f64; 21] {
    let mut p = [0.0f64; 21];
    for idx in 0..7 {
        let kv = k[idx];
        let u = &rxns[net[idx]].u;
        for t in 0..21 { p[t] += kv * u[t]; }
    }
    p
}

// 5D reduced Nelder-Mead! Fix k[0]=1 (0->P) and k[4]=1 (X1+X2->P) by time & uniform conc scaling!
fn nelder_mead_5d(
    rxns: &[Rxn], net: &[usize; 7], init_x: &[f64; 5], zs: &[f64], target_5: bool, max_iter: usize
) -> (f64, [f64; 7]) {
    let mut buf = vec![0.0; zs.len()];
    let to_k = |x: &[f64; 5]| -> [f64; 7] {
        [1.0, x[0].exp(), x[1].exp(), x[2].exp(), 1.0, x[3].exp(), x[4].exp()]
    };
    let eval_x = |x: &[f64; 5], buf: &mut [f64]| -> f64 {
        for &v in x { if v.abs() > 16.0 { return 10.0 + v.abs(); } }
        let k = to_k(x);
        let p = build_p7(rxns, net, &k);
        match eval_curve(&p, zs, buf) {
            Some((_, m4, m5)) => if target_5 { -m5 } else { -m4 },
            None => 10.0,
        }
    };
    let mut simp: [(f64, [f64; 5]); 6] = [(0.0, [0.0; 5]); 6];
    let mut x0 = *init_x;
    for v in &mut x0 { *v = v.clamp(-14.0, 14.0); }
    simp[0] = (eval_x(&x0, &mut buf), x0);
    for i in 0..5 {
        let mut xi = x0;
        xi[i] += 1.2;
        simp[i + 1] = (eval_x(&xi, &mut buf), xi);
    }
    for _ in 0..max_iter {
        simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        if simp[0].0 < -0.05 { break; }
        let mut c = [0.0; 5];
        for j in 0..5 { for i in 0..5 { c[i] += simp[j].1[i]; } }
        for i in 0..5 { c[i] /= 5.0; }
        let w = simp[5].1;
        let mut xr = [0.0; 5];
        for i in 0..5 { xr[i] = c[i] + (c[i] - w[i]); }
        let fr = eval_x(&xr, &mut buf);
        if fr < simp[4].0 && fr >= simp[0].0 {
            simp[5] = (fr, xr);
        } else if fr < simp[0].0 {
            let mut xe = [0.0; 5];
            for i in 0..5 { xe[i] = c[i] + 2.0 * (xr[i] - c[i]); }
            let fe = eval_x(&xe, &mut buf);
            simp[5] = if fe < fr { (fe, xe) } else { (fr, xr) };
        } else {
            let mut xc = [0.0; 5];
            for i in 0..5 { xc[i] = c[i] + 0.5 * (w[i] - c[i]); }
            let fc = eval_x(&xc, &mut buf);
            if fc < simp[5].0 {
                simp[5] = (fc, xc);
            } else {
                let bx = simp[0].1;
                for j in 1..6 {
                    let mut xn = [0.0; 5];
                    for i in 0..5 { xn[i] = bx[i] + 0.5 * (simp[j].1[i] - bx[i]); }
                    simp[j] = (eval_x(&xn, &mut buf), xn);
                }
            }
        }
    }
    simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
    (-simp[0].0, to_k(&simp[0].1))
}

fn check_basic_signs(rxns: &[Rxn], net: &[usize; 7]) -> bool {
    let (mut pos, mut neg) = ([false; 3], [false; 3]);
    for &rj in net {
        for sp in 0..3 {
            if rxns[rj].n[sp] > 0 { pos[sp] = true; }
            if rxns[rj].n[sp] < 0 { neg[sp] = true; }
        }
    }
    pos[0] && pos[1] && pos[2] && neg[0] && neg[1] && neg[2]
}

fn find_good_perm_5(rxns: &[Rxn], perm_tab: &[[usize; 49]; 6], net: &[usize; 7]) -> Option<usize> {
    let test_k = [1.0, 1.37, 2.11, 0.73, 1.0, 1.83, 0.59];
    let test_zs = [0.01, 1.0, 100.0];
    let mut buf = [0.0; 3];
    for pi in 0..6 {
        let mut pnet = [0usize; 7];
        for r in 0..7 {
            let rj = perm_tab[pi][net[r]];
            pnet[complex_to_r_idx(rxns[rj].r)] = rj;
        }
        let p = build_p7(rxns, &pnet, &test_k);
        if eval_curve(&p, &test_zs, &mut buf).is_some() && resultant_deg_ge_5(&p) {
            return Some(pi);
        }
    }
    None
}

fn main() {
    let t0 = Instant::now();
    let rxns = Arc::new(build_rxns());
    let perm_tab = Arc::new(build_perm_table(&rxns));

    // Collect all canonical 7-distinct-reactant (3,7,3) networks that ALSO have resultant degree >= 5!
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
                                if !is_canon { continue; }
                                if let Some(pi) = find_good_perm_5(&rxns, &perm_tab, &net) {
                                    let mut pnet = [0usize; 7];
                                    for r in 0..7 {
                                        let rj = perm_tab[pi][net[r]];
                                        pnet[complex_to_r_idx(rxns[rj].r)] = rj;
                                    }
                                    nets.push(pnet);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("Canonical 7-distinct-reactant (3,7,3) nets with res_deg>=5: {} ({:.2}s)", nets.len(), t0.elapsed().as_secs_f64());

    let nets = Arc::new(nets);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let n_ge3 = Arc::new(AtomicUsize::new(0));
    let n_ge4 = Arc::new(AtomicUsize::new(0));
    let n_ge5 = Arc::new(AtomicUsize::new(0));
    let lock = Arc::new(Mutex::new(()));
    let zs_c: Arc<Vec<f64>> = Arc::new((0..160).map(|i| 10f64.powf(-7.0 + 14.0 * (i as f64) / 159.0)).collect());
    let zs_f: Arc<Vec<f64>> = Arc::new((0..900).map(|i| 10f64.powf(-8.0 + 16.0 * (i as f64) / 899.0)).collect());

    let mut handles = Vec::new();
    for tid in 0..10usize {
        let rxns = Arc::clone(&rxns);
        let nets = Arc::clone(&nets);
        let next_idx = Arc::clone(&next_idx);
        let n_ge3 = Arc::clone(&n_ge3);
        let n_ge4 = Arc::clone(&n_ge4);
        let n_ge5 = Arc::clone(&n_ge5);
        let lock = Arc::clone(&lock);
        let zs_c = Arc::clone(&zs_c);
        let zs_f = Arc::clone(&zs_f);

        handles.push(thread::spawn(move || {
            let mut rng = Rng(0xFACEFEED12345678u64 ^ ((tid as u64 + 1) * 0x9E3779B97F4A7C15));
            let mut buf_c = vec![0.0f64; zs_c.len()];
            loop {
                let start = next_idx.fetch_add(64, Ordering::Relaxed);
                if start >= nets.len() { break; }
                let end = (start + 64).min(nets.len());
                for idx in start..end {
                    let pnet = nets[idx];
                    // Sample 250 points in REDUCED 5D space!
                    let mut best_sc = 0usize;
                    let mut best_m4 = -1e9f64;
                    let mut best_x = [0.0f64; 5];
                    for _ in 0..250 {
                        let x = [
                            rng.uniform(-9.0, 9.0), rng.uniform(-9.0, 9.0),
                            rng.uniform(-9.0, 9.0), rng.uniform(-9.0, 9.0), rng.uniform(-9.0, 9.0),
                        ];
                        let k = [1.0, x[0].exp(), x[1].exp(), x[2].exp(), 1.0, x[3].exp(), x[4].exp()];
                        let p = build_p7(&rxns, &pnet, &k);
                        if let Some((sc, m4, m5)) = eval_curve(&p, &zs_c, &mut buf_c) {
                            if sc > best_sc || (sc == best_sc && m4 > best_m4) {
                                best_sc = sc; best_m4 = m4; best_x = x;
                            }
                            if m5 > 1e-4 { break; }
                        }
                    }
                    if best_sc >= 3 {
                        n_ge3.fetch_add(1, Ordering::Relaxed);
                        // Try 3 restarts for 4 roots, and if 4 roots found try 10 restarts for 5 roots!
                        let mut got4 = false;
                        let mut k4_best = [1.0; 7];
                        let mut m4_best = -1e9f64;
                        for rt in 0..3 {
                            let mut sx = best_x;
                            if rt > 0 { for i in 0..5 { sx[i] += rng.uniform(-2.0, 2.0); } }
                            let (m4_o, k4_o) = nelder_mead_5d(&rxns, &pnet, &sx, &zs_c, false, 500);
                            if m4_o > 1e-4 {
                                let p4 = build_p7(&rxns, &pnet, &k4_o);
                                let r4 = verify_roots_strict(&p4, &zs_f);
                                if r4.len() >= 4 {
                                    got4 = true;
                                    if m4_o > m4_best { m4_best = m4_o; k4_best = k4_o; }
                                    break;
                                }
                            }
                        }
                        if got4 {
                            let c4 = n_ge4.fetch_add(1, Ordering::Relaxed) + 1;
                            let x4 = [k4_best[1].ln(), k4_best[2].ln(), k4_best[3].ln(), k4_best[5].ln(), k4_best[6].ln()];
                            let mut got5 = false;
                            for rt in 0..10 {
                                let mut sx = x4;
                                if rt > 0 { for i in 0..5 { sx[i] += rng.uniform(-2.5, 2.5); } }
                                let (m5_o, k5_o) = nelder_mead_5d(&rxns, &pnet, &sx, &zs_f, true, 1200);
                                if m5_o > 1e-4 {
                                    let p5 = build_p7(&rxns, &pnet, &k5_o);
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
                            if !got5 && c4 <= 10 {
                                let _g = lock.lock().unwrap();
                                println!("  (3,7,3) 7-dist 4-root #{}: m4={:.3e} net={:?}", c4, m4_best, pnet);
                            }
                        }
                    }
                }
            }
        }));
    }
    for h in handles { h.join().unwrap(); }
    println!(
        "DONE ({:.2}s): res_deg>=5 nets: {}, >=3: {}, STRICT>=4: {}, STRICT>=5: {}",
        t0.elapsed().as_secs_f64(),
        nets.len(),
        n_ge3.load(Ordering::Relaxed),
        n_ge4.load(Ordering::Relaxed),
        n_ge5.load(Ordering::Relaxed)
    );
}
