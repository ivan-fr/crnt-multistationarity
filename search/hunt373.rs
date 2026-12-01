use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

// 7 quadratic zero-one reactant complexes:
// 0: (0,0,0), 1: (1,0,0), 2: (0,1,0), 3: (0,0,1), 4: (1,1,0), 5: (1,0,1), 6: (0,1,1)
const REACTANTS: [[u8; 3]; 7] = [
    [0, 0, 0],
    [1, 0, 0],
    [0, 1, 0],
    [0, 0, 1],
    [1, 1, 0],
    [1, 0, 1],
    [0, 1, 1],
];

const PRODUCTS: [[u8; 3]; 8] = [
    [0, 0, 0],
    [1, 0, 0],
    [0, 1, 0],
    [0, 0, 1],
    [1, 1, 0],
    [1, 0, 1],
    [0, 1, 1],
    [1, 1, 1],
];

#[derive(Clone, Copy)]
struct Rxn {
    r: [u8; 3],
    p: [u8; 3],
    n: [i8; 3],
    u: [f64; 21],
}

fn build_rxns() -> Vec<Rxn> {
    // 21-vector layout:
    // f1 (x): +[0, y, z, yz], -[x, xy, xz] -> 0..6
    // f2 (y): +[0, x, z, xz], -[y, xy, yz] -> 7..13
    // f3 (z): +[0, x, y, xy], -[z, xz, yz] -> 14..20
    let idx_map = |sp: usize, r: [u8; 3]| -> usize {
        match sp {
            0 => match r {
                [0, 0, 0] => 0,
                [0, 1, 0] => 1,
                [0, 0, 1] => 2,
                [0, 1, 1] => 3,
                [1, 0, 0] => 4,
                [1, 1, 0] => 5,
                [1, 0, 1] => 6,
                _ => unreachable!(),
            },
            1 => match r {
                [0, 0, 0] => 7,
                [1, 0, 0] => 8,
                [0, 0, 1] => 9,
                [1, 0, 1] => 10,
                [0, 1, 0] => 11,
                [1, 1, 0] => 12,
                [0, 1, 1] => 13,
                _ => unreachable!(),
            },
            2 => match r {
                [0, 0, 0] => 14,
                [1, 0, 0] => 15,
                [0, 1, 0] => 16,
                [1, 1, 0] => 17,
                [0, 0, 1] => 18,
                [1, 0, 1] => 19,
                [0, 1, 1] => 20,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    };

    let mut out = Vec::with_capacity(49);
    for &r in &REACTANTS {
        for &p in &PRODUCTS {
            if p == r {
                continue;
            }
            let n = [
                p[0] as i8 - r[0] as i8,
                p[1] as i8 - r[1] as i8,
                p[2] as i8 - r[2] as i8,
            ];
            let mut u = [0.0; 21];
            for sp in 0..3 {
                if n[sp] != 0 {
                    u[idx_map(sp, r)] = 1.0;
                }
            }
            out.push(Rxn { r, p, n, u });
        }
    }
    out
}

fn fmt_complex(c: [u8; 3]) -> String {
    let names = ["X1", "X2", "X3"];
    let parts: Vec<&str> = (0..3).filter(|&i| c[i] == 1).map(|i| names[i]).collect();
    if parts.is_empty() {
        "0".to_string()
    } else {
        parts.join("+")
    }
}

fn fmt_rxn(r: &Rxn) -> String {
    format!("{} -> {}", fmt_complex(r.r), fmt_complex(r.p))
}

// Fast xorshift64* PRNG
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * self.next_f64()
    }
}

// Permute a 21-param vector under species permutation perm: new_sp_i = old_sp_{perm[i]}
// Actually easier: permute the reaction indices directly!
fn permute_complex(c: [u8; 3], perm: [usize; 3]) -> [u8; 3] {
    [c[perm[0]], c[perm[1]], c[perm[2]]]
}

fn complex_to_r_idx(c: [u8; 3]) -> usize {
    match c {
        [0, 0, 0] => 0,
        [1, 0, 0] => 1,
        [0, 1, 0] => 2,
        [0, 0, 1] => 3,
        [1, 1, 0] => 4,
        [1, 0, 1] => 5,
        [0, 1, 1] => 6,
        _ => unreachable!(),
    }
}

const PERMS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

// Build permutation table perm_rxn[p][rxn_idx] -> permuted rxn_idx
fn build_perm_table(rxns: &[Rxn]) -> [[usize; 49]; 6] {
    let mut tab = [[0usize; 49]; 6];
    for pi in 0..6 {
        let perm = PERMS[pi];
        for j in 0..49 {
            let pr = permute_complex(rxns[j].r, perm);
            let pp = permute_complex(rxns[j].p, perm);
            let mut found = 99;
            for k in 0..49 {
                if rxns[k].r == pr && rxns[k].p == pp {
                    found = k;
                    break;
                }
            }
            tab[pi][j] = found;
        }
    }
    tab
}

// Evaluate normalized h(z) on grid zs, return (sign_changes, margin4, margin5)
#[inline]
fn eval_curve(p: &[f64; 21], zs: &[f64], buf: &mut [f64]) -> Option<(usize, f64, f64)> {
    let (b10, b12, b13, b123, a11, a112, a113) = (p[0], p[1], p[2], p[3], p[4], p[5], p[6]);
    let (b20, b21, b23, b213, a22, a212, a223) = (p[7], p[8], p[9], p[10], p[11], p[12], p[13]);
    let (b30, b31, b32, b312, a33, a313, a323) = (p[14], p[15], p[16], p[17], p[18], p[19], p[20]);

    let n = zs.len();
    for i in 0..n {
        let z = zs[i];
        let a2 = -((a22 + a223 * z) * a112 + a212 * (b12 + b123 * z));
        let b2 = (b20 + b23 * z) * a112 - (a22 + a223 * z) * (a11 + a113 * z)
            + (b21 + b213 * z) * (b12 + b123 * z)
            - a212 * (b10 + b13 * z);
        let c2 = (b20 + b23 * z) * (a11 + a113 * z) + (b21 + b213 * z) * (b10 + b13 * z);
        let y = if a2 < -1e-28 {
            if c2 <= 1e-28 {
                return None;
            }
            let disc = (b2 * b2 - 4.0 * a2 * c2).max(0.0);
            let sq = disc.sqrt();
            if b2 >= 0.0 {
                (b2 + sq) / (-2.0 * a2)
            } else {
                2.0 * c2 / (-b2 + sq)
            }
        } else if a2.abs() <= 1e-28 {
            if b2 >= -1e-28 || c2 <= 1e-28 {
                return None;
            }
            -c2 / b2
        } else {
            return None;
        };
        if !(y > 0.0 && y.is_finite()) {
            return None;
        }
        let d1 = a11 + a112 * y + a113 * z;
        if d1 <= 1e-28 {
            return None;
        }
        let x = (b10 + b12 * y + b13 * z + b123 * y * z) / d1;
        if !(x > 0.0 && x.is_finite()) {
            return None;
        }
        let pos = b30 + b31 * x + b32 * y + b312 * x * y;
        let neg = (a33 + a313 * x + a323 * y) * z;
        let denom = pos + neg;
        if denom <= 1e-30 {
            return None;
        }
        buf[i] = (pos - neg) / denom;
    }

    let mut sc = 0usize;
    let mut prev = buf[0];
    for i in 1..n {
        let cur = buf[i];
        if prev * cur < 0.0 {
            sc += 1;
        }
        if cur != 0.0 {
            prev = cur;
        }
    }

    // DP for best 5-alternating (4 roots) and 6-alternating (5 roots) margins
    let mut m4 = -1e9f64;
    let mut m5 = -1e9f64;
    for &start in &[1.0f64, -1.0f64] {
        let mut c0 = -1e9f64;
        let mut c1 = -1e9f64;
        let mut c2 = -1e9f64;
        let mut c3 = -1e9f64;
        let mut c4 = -1e9f64;
        let mut c5 = -1e9f64;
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

#[inline]
fn build_p(rxns: &[Rxn], net: &[usize], k: &[f64]) -> [f64; 21] {
    let mut p = [0.0f64; 21];
    for (idx, &rj) in net.iter().enumerate() {
        let kv = k[idx];
        let u = &rxns[rj].u;
        for t in 0..21 {
            p[t] += kv * u[t];
        }
    }
    p
}

// Nelder-Mead optimizer on log(k[1..m]) (fixing k[0] = 1.0) to maximize margin_target (4 or 5 roots)
fn nelder_mead(
    rxns: &[Rxn],
    net: &[usize],
    init_lk: &[f64],
    zs: &[f64],
    target_5: bool,
    max_iter: usize,
) -> (f64, Vec<f64>) {
    let m = net.len();
    let d = m - 1; // k[0] = 1 fixed
    let mut buf = vec![0.0; zs.len()];

    let eval_lk = |x: &[f64], buf: &mut [f64]| -> f64 {
        let mut k = vec![1.0; m];
        for i in 0..d {
            if x[i].abs() > 28.0 {
                return 10.0 + x[i].abs();
            }
            k[i + 1] = x[i].exp();
        }
        let p = build_p(rxns, net, &k);
        match eval_curve(&p, zs, buf) {
            Some((_, m4, m5)) => if target_5 { -m5 } else { -m4 },
            None => 10.0,
        }
    };

    let mut simp: Vec<(f64, Vec<f64>)> = Vec::with_capacity(d + 1);
    let x0: Vec<f64> = init_lk[1..m].iter().map(|v| v - init_lk[0]).collect();
    let f0 = eval_lk(&x0, &mut buf);
    simp.push((f0, x0.clone()));
    for i in 0..d {
        let mut xi = x0.clone();
        xi[i] += 0.8;
        let fi = eval_lk(&xi, &mut buf);
        simp.push((fi, xi));
    }

    for _ in 0..max_iter {
        simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
        if simp[0].0 < -0.02 {
            // Strong positive margin found! Keep polishing a bit? Actually break if very strong
            if simp[0].0 < -0.05 { break; }
        }
        let mut centroid = vec![0.0; d];
        for j in 0..d {
            for i in 0..d {
                centroid[i] += simp[j].1[i];
            }
        }
        for i in 0..d {
            centroid[i] /= d as f64;
        }
        let worst = &simp[d].1;
        let xr: Vec<f64> = (0..d).map(|i| centroid[i] + (centroid[i] - worst[i])).collect();
        let fr = eval_lk(&xr, &mut buf);
        if fr < simp[d - 1].0 && fr >= simp[0].0 {
            simp[d] = (fr, xr);
        } else if fr < simp[0].0 {
            let xe: Vec<f64> = (0..d).map(|i| centroid[i] + 2.0 * (xr[i] - centroid[i])).collect();
            let fe = eval_lk(&xe, &mut buf);
            if fe < fr {
                simp[d] = (fe, xe);
            } else {
                simp[d] = (fr, xr);
            }
        } else {
            let xc: Vec<f64> = (0..d).map(|i| centroid[i] + 0.5 * (worst[i] - centroid[i])).collect();
            let fc = eval_lk(&xc, &mut buf);
            if fc < simp[d].0 {
                simp[d] = (fc, xc);
            } else {
                let best_x = simp[0].1.clone();
                for j in 1..=d {
                    let xn: Vec<f64> = (0..d).map(|i| best_x[i] + 0.5 * (simp[j].1[i] - best_x[i])).collect();
                    let fnv = eval_lk(&xn, &mut buf);
                    simp[j] = (fnv, xn);
                }
            }
        }
    }
    simp.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));
    let mut full_k = vec![1.0; m];
    for i in 0..d {
        full_k[i + 1] = simp[0].1[i].exp();
    }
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
        if eval_curve(&p, &test_zs, &mut buf).is_some() {
            return Some(pi);
        }
    }
    None
}

fn main() {
    let t0 = Instant::now();
    let rxns = Arc::new(build_rxns());
    let perm_tab = Arc::new(build_perm_table(&rxns));

    // Build all canonical 7-distinct-reactant (3, 7, 3) networks (up to S3 species symmetry)
    println!("Generating canonical 7-distinct-reactant (3,7,3) networks...");
    let mut nets: Vec<[usize; 7]> = Vec::new();
    // Each reactant r in 0..7 has 7 choices of reaction index: r*7 + c (c in 0..7)
    let mut total_raw = 0usize;
    for c0 in 0..7usize {
        for c1 in 0..7usize {
            for c2 in 0..7usize {
                for c3 in 0..7usize {
                    for c4 in 0..7usize {
                        for c5 in 0..7usize {
                            for c6 in 0..7usize {
                                total_raw += 1;
                                let net = [
                                    c0,
                                    7 + c1,
                                    14 + c2,
                                    21 + c3,
                                    28 + c4,
                                    35 + c5,
                                    42 + c6,
                                ];
                                if !check_basic_signs(&rxns, &net) {
                                    continue;
                                }
                                // Canonical check under S3
                                let mut is_canon = true;
                                for pi in 1..6 {
                                    let mut pnet = [0usize; 7];
                                    for r in 0..7 {
                                        let rj = perm_tab[pi][net[r]];
                                        let new_r = complex_to_r_idx(rxns[rj].r);
                                        pnet[new_r] = rj;
                                    }
                                    if pnet < net {
                                        is_canon = false;
                                        break;
                                    }
                                }
                                if is_canon {
                                    nets.push(net);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!(
        "Raw: {}, after sign filter + S3 dedup: {} networks ({:.2}s)",
        total_raw,
        nets.len(),
        t0.elapsed().as_secs_f64()
    );

    let nets = Arc::new(nets);
    let n_threads = 10usize;
    let next_idx = Arc::new(AtomicUsize::new(0));
    let n_ge3 = Arc::new(AtomicUsize::new(0));
    let n_ge4 = Arc::new(AtomicUsize::new(0));
    let n_ge5 = Arc::new(AtomicUsize::new(0));
    let hits = Arc::new(Mutex::new(Vec::<String>::new()));

    // Precompute coarse and fine log grids
    let zs_coarse: Arc<Vec<f64>> = Arc::new(
        (0..120)
            .map(|i| 10f64.powf(-6.0 + 12.0 * (i as f64) / 119.0))
            .collect(),
    );
    let zs_fine: Arc<Vec<f64>> = Arc::new(
        (0..600)
            .map(|i| 10f64.powf(-7.0 + 14.0 * (i as f64) / 599.0))
            .collect(),
    );

    let mut handles = Vec::new();
    for tid in 0..n_threads {
        let rxns = Arc::clone(&rxns);
        let perm_tab = Arc::clone(&perm_tab);
        let nets = Arc::clone(&nets);
        let next_idx = Arc::clone(&next_idx);
        let n_ge3 = Arc::clone(&n_ge3);
        let n_ge4 = Arc::clone(&n_ge4);
        let n_ge5 = Arc::clone(&n_ge5);
        let hits = Arc::clone(&hits);
        let zs_coarse = Arc::clone(&zs_coarse);
        let zs_fine = Arc::clone(&zs_fine);

        handles.push(thread::spawn(move || {
            let mut rng = Rng(0x9E3779B97F4A7C15u64 ^ ((tid as u64 + 1) * 0xBF58476D1CE4E5B9));
            let mut buf_c = vec![0.0f64; zs_coarse.len()];
            let mut buf_f = vec![0.0f64; zs_fine.len()];

            loop {
                let start = next_idx.fetch_add(256, Ordering::Relaxed);
                if start >= nets.len() {
                    break;
                }
                let end = (start + 256).min(nets.len());
                for idx in start..end {
                    let net = nets[idx];
                    let Some(pi) = find_good_perm(&rxns, &perm_tab, &net) else {
                        continue;
                    };
                    let pnet: [usize; 7] = [
                        perm_tab[pi][net[0]],
                        perm_tab[pi][net[1]],
                        perm_tab[pi][net[2]],
                        perm_tab[pi][net[3]],
                        perm_tab[pi][net[4]],
                        perm_tab[pi][net[5]],
                        perm_tab[pi][net[6]],
                    ];

                    let mut best_sc = 0usize;
                    let mut best_m4 = -1e9f64;
                    let mut best_lk = [0.0f64; 7];

                    for _ in 0..60 {
                        let mut k = [1.0f64; 7];
                        let mut lk = [0.0f64; 7];
                        for j in 1..7 {
                            let lv = rng.uniform(-9.0, 9.0);
                            lk[j] = lv;
                            k[j] = lv.exp();
                        }
                        let p = build_p(&rxns, &pnet, &k);
                        if let Some((sc, m4, m5)) = eval_curve(&p, &zs_coarse, &mut buf_c) {
                            if sc > best_sc || (sc == best_sc && m4 > best_m4) {
                                best_sc = sc;
                                best_m4 = m4;
                                best_lk = lk;
                            }
                            if m5 > 1e-5 {
                                break;
                            }
                        }
                    }

                    if best_sc >= 3 {
                        n_ge3.fetch_add(1, Ordering::Relaxed);
                        // Optimize for 4 roots first, then 5 roots!
                        let (m4_opt, k4) = nelder_mead(&rxns, &pnet, &best_lk, &zs_coarse, false, 350);
                        if m4_opt > 1e-4 {
                            let p4 = build_p(&rxns, &pnet, &k4);
                            if let Some((sc4, m4_f, m5_f)) = eval_curve(&p4, &zs_fine, &mut buf_f) {
                                if sc4 >= 4 && m4_f > 1e-4 {
                                    let c4 = n_ge4.fetch_add(1, Ordering::Relaxed) + 1;
                                    // Try pushing to 5 roots!
                                    let lk4: Vec<f64> = k4.iter().map(|v| v.ln()).collect();
                                    let (m5_opt, k5) = nelder_mead(&rxns, &pnet, &lk4, &zs_fine, true, 600);
                                    let p5 = build_p(&rxns, &pnet, &k5);
                                    let sc5 = eval_curve(&p5, &zs_fine, &mut buf_f).map(|x| x.0).unwrap_or(0);
                                    if sc5 >= 5 && m5_opt > 1e-4 {
                                        let c5 = n_ge5.fetch_add(1, Ordering::Relaxed) + 1;
                                        let desc = format!(
                                            "*** (3,7,3) 5-ROOT HIT #{}! margin5={:.4e} net={:?} k={:?} ***",
                                            c5, m5_opt, pnet, k5
                                        );
                                        println!("{}", desc);
                                        hits.lock().unwrap().push(desc);
                                    } else if c4 <= 15 {
                                        let desc = format!(
                                            "  (3,7,3) 4-root hit #{}: sc={} m4={:.4e} m5_best={:.4e} net={:?} k={:?}",
                                            c4, sc4, m4_f, m5_opt.max(m5_f), pnet, k4
                                        );
                                        println!("{}", desc);
                                        hits.lock().unwrap().push(desc);
                                    }
                                }
                            }
                        } else {
                            // Also try direct 5-root NM from best_lk
                            let (m5_opt, k5) = nelder_mead(&rxns, &pnet, &best_lk, &zs_coarse, true, 300);
                            if m5_opt > 1e-4 {
                                let p5 = build_p(&rxns, &pnet, &k5);
                                if let Some((sc5, _, m5_f)) = eval_curve(&p5, &zs_fine, &mut buf_f) {
                                    if sc5 >= 5 && m5_f > 1e-4 {
                                        let c5 = n_ge5.fetch_add(1, Ordering::Relaxed) + 1;
                                        let desc = format!(
                                            "*** (3,7,3) DIRECT 5-ROOT HIT #{}! margin5={:.4e} net={:?} k={:?} ***",
                                            c5, m5_f, pnet, k5
                                        );
                                        println!("{}", desc);
                                        hits.lock().unwrap().push(desc);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }));
    }

    for h in handles {
        h.join().unwrap();
    }

    println!(
        "\nDONE in {:.2}s! Networks with >=3 roots: {}, >=4 roots: {}, >=5 roots: {}",
        t0.elapsed().as_secs_f64(),
        n_ge3.load(Ordering::Relaxed),
        n_ge4.load(Ordering::Relaxed),
        n_ge5.load(Ordering::Relaxed)
    );
    let h = hits.lock().unwrap();
    println!("Recorded hits: {}", h.len());
    for line in h.iter().take(20) {
        println!("{}", line);
    }
    // Print human-readable reactions for first 5 hits if any
    for &idx in &[0usize] {
        let _ = idx;
    }
    let _ = fmt_rxn;
}
