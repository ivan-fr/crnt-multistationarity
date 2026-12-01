use pandroots::{all_roots, Options as UniOptions, C as UniC};
use pandsysroots::{solve, Options as SysOptions, Poly, System};

fn routh_hurwitz_3x3(j: [[f64; 3]; 3]) -> (f64, f64, f64, f64, bool) {
    let tr = j[0][0] + j[1][1] + j[2][2];
    let a1 = -tr;
    let m01 = j[0][0] * j[1][1] - j[0][1] * j[1][0];
    let m02 = j[0][0] * j[2][2] - j[0][2] * j[2][0];
    let m12 = j[1][1] * j[2][2] - j[1][2] * j[2][1];
    let a2 = m01 + m02 + m12;
    let det = j[0][0] * (j[1][1] * j[2][2] - j[1][2] * j[2][1])
        - j[0][1] * (j[1][0] * j[2][2] - j[1][2] * j[2][0])
        + j[0][2] * (j[1][0] * j[2][1] - j[1][1] * j[2][0]);
    let a3 = -det;
    let rh = a1 * a2 - a3;
    let stable = a1 > 0.0 && a2 > 0.0 && a3 > 0.0 && rh > 0.0;
    (a1, a2, a3, rh, stable)
}

fn certify_383() {
    println!("==========================================================================");
    println!("1. (3, 8, 3) TRISTABLE QUADRATIC ZERO-ONE NETWORK — k = (6,1,7,150,219,116,225,21)");
    println!("==========================================================================");
    // f1 = 6 - 335*x1*x2 + 21*x2*x3
    // f2 = x1 - 7*x2 + 150*x3 - 219*x1*x2
    // f3 = x1 - 150*x3 + 335*x1*x2 - 225*x1*x3
    let f1 = Poly::real(
        3,
        &[
            (vec![0, 0, 0], 6.0),
            (vec![1, 1, 0], -335.0),
            (vec![0, 1, 1], 21.0),
        ],
    );
    let f2 = Poly::real(
        3,
        &[
            (vec![1, 0, 0], 1.0),
            (vec![0, 1, 0], -7.0),
            (vec![0, 0, 1], 150.0),
            (vec![1, 1, 0], -219.0),
        ],
    );
    let f3 = Poly::real(
        3,
        &[
            (vec![1, 0, 0], 1.0),
            (vec![0, 0, 1], -150.0),
            (vec![1, 1, 0], 335.0),
            (vec![1, 0, 1], -225.0),
        ],
    );
    let sys = System::new(vec![f1, f2, f3]);
    let out = solve(&sys, &SysOptions::default());
    println!(
        "pandsysroots (no homotopy): complete={}, certified={}, bound={}, bezout={}",
        out.complete, out.certified, out.bound, out.bezout
    );
    assert!(out.complete, "Expected complete certification for (3,8,3)!");

    let mut pos_sols: Vec<(f64, f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        assert!(b.certified, "All balls must be certified!");
        if b.real == Some(true)
            && b.center[0].re > 0.0
            && b.center[1].re > 0.0
            && b.center[2].re > 0.0
        {
            pos_sols.push((b.center[0].re, b.center[1].re, b.center[2].re, b.radius));
        }
    }
    pos_sols.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
    assert_eq!(pos_sols.len(), 5, "Expected exactly 5 positive steady states!");

    let mut stable_cnt = 0usize;
    for (idx, &(x1, x2, x3, rad)) in pos_sols.iter().enumerate() {
        let j = [
            [-335.0 * x2, -335.0 * x1 + 21.0 * x3, 21.0 * x2],
            [1.0 - 219.0 * x2, -7.0 - 219.0 * x1, 150.0],
            [1.0 + 335.0 * x2 - 225.0 * x3, 335.0 * x1, -150.0 - 225.0 * x1],
        ];
        let (a1, a2, a3, rh, stable) = routh_hurwitz_3x3(j);
        if stable {
            stable_cnt += 1;
        }
        println!(
            "  E{}: x=({:.12}, {:.12}, {:.12}) rad={:.2e} | detJ={:+.4e} a1={:.2} a1*a2-a3={:+.3e} stable={}",
            idx + 1, x1, x2, x3, rad, -a3, a1, rh, stable
        );
        let _ = a2;
    }
    assert_eq!(stable_cnt, 3, "Expected exactly 3 exponentially stable steady states!");

    // Cross-check with pandroots on reduced degree-5 univariate polynomial P(x2) (descending order)
    let coeffs_desc = [
        UniC::new(25164195.0, 0.0),
        UniC::new(-446117413.0, 0.0),
        UniC::new(2022114507.0, 0.0),
        UniC::new(-529483350.0, 0.0),
        UniC::new(19510800.0, 0.0),
        UniC::new(-135000.0, 0.0),
    ];
    let (uroots, ucert, _) = all_roots(&coeffs_desc, &UniOptions::default());
    assert!(ucert, "pandroots failed to certify P(x2)!");
    let mut ux2: Vec<f64> = uroots.iter().map(|r| {
        assert!(r.z.im.abs() < 1e-10 && r.radius < 1e-10 && r.mult == 1);
        r.z.re
    }).collect();
    ux2.sort_by(|a, b| a.partial_cmp(b).unwrap());
    assert_eq!(ux2.len(), 5);
    let max_diff = ux2.iter().zip(pos_sols.iter()).map(|(u, s)| (u - s.1).abs()).fold(0.0f64, f64::max);
    println!("pandroots univariate cross-check: certified={}, 5 simple real positive roots, max|x2_sys - x2_uni|={:.2e}", ucert, max_diff);
    assert!(max_diff < 1e-10, "Mismatch between pandsysroots and pandroots!");
    println!("==> (3, 8, 3) TRISTABILITY CERTIFIED (5 positive steady states, 3 stable, 2 unstable)!\n");
}

fn certify_373() {
    println!("==========================================================================");
    println!("2. (3, 7, 3) 4-STATE QUADRATIC ZERO-ONE NETWORK — k = (724,4959,41,17147,9,50,55)");
    println!("==========================================================================");
    // f1 = 724 - 4959*x1 - 9*x1*x2 + 55*x2*x3
    // f2 = 724 + 4959*x1 - 41*x2 - 9*x1*x2 + 50*x1*x3
    // f3 = 724 + 4959*x1 + 41*x2 - 17147*x3
    let f1 = Poly::real(
        3,
        &[
            (vec![0, 0, 0], 724.0),
            (vec![1, 0, 0], -4959.0),
            (vec![1, 1, 0], -9.0),
            (vec![0, 1, 1], 55.0),
        ],
    );
    let f2 = Poly::real(
        3,
        &[
            (vec![0, 0, 0], 724.0),
            (vec![1, 0, 0], 4959.0),
            (vec![0, 1, 0], -41.0),
            (vec![1, 1, 0], -9.0),
            (vec![1, 0, 1], 50.0),
        ],
    );
    let f3 = Poly::real(
        3,
        &[
            (vec![0, 0, 0], 724.0),
            (vec![1, 0, 0], 4959.0),
            (vec![0, 1, 0], 41.0),
            (vec![0, 0, 1], -17147.0),
        ],
    );
    let sys = System::new(vec![f1, f2, f3]);
    let out = solve(&sys, &SysOptions::default());
    println!(
        "pandsysroots (no homotopy): complete={}, certified={}, bound={}, bezout={}",
        out.complete, out.certified, out.bound, out.bezout
    );
    assert!(out.complete, "Expected complete certification for (3,7,3)!");

    let mut pos_sols: Vec<(f64, f64, f64, f64)> = Vec::new();
    for b in &out.balls {
        assert!(b.certified, "All balls must be certified!");
        if b.real == Some(true)
            && b.center[0].re > 0.0
            && b.center[1].re > 0.0
            && b.center[2].re > 0.0
        {
            pos_sols.push((b.center[0].re, b.center[1].re, b.center[2].re, b.radius));
        }
    }
    pos_sols.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
    assert_eq!(pos_sols.len(), 4, "Expected exactly 4 positive steady states!");

    let mut stable_cnt = 0usize;
    for (idx, &(x1, x2, x3, rad)) in pos_sols.iter().enumerate() {
        let j = [
            [-4959.0 - 9.0 * x2, -9.0 * x1 + 55.0 * x3, 55.0 * x2],
            [4959.0 - 9.0 * x2 + 50.0 * x3, -41.0 - 9.0 * x1, 50.0 * x1],
            [4959.0, 41.0, -17147.0],
        ];
        let (a1, _a2, a3, rh, stable) = routh_hurwitz_3x3(j);
        if stable {
            stable_cnt += 1;
        }
        println!(
            "  E{}: x=({:.12}, {:.12}, {:.12}) rad={:.2e} | detJ={:+.4e} a1={:.2} a1*a2-a3={:+.3e} stable={}",
            idx + 1, x1, x2, x3, rad, -a3, a1, rh, stable
        );
    }
    assert_eq!(stable_cnt, 2, "Expected exactly 2 exponentially stable steady states!");

    // Cross-check with pandroots on reduced degree-4 polynomial P7(x2) (descending order)
    let coeffs_desc = [
        UniC::new(271664360.0, 0.0),
        UniC::new(-395347128651.0, 0.0),
        UniC::new(194174263012093.0, 0.0),
        UniC::new(-34542690037985153.0, 0.0),
        UniC::new(1163792125097648488.0, 0.0),
    ];
    let (uroots, ucert, _) = all_roots(&coeffs_desc, &UniOptions::default());
    assert!(ucert, "pandroots failed to certify P7(x2)!");
    let mut ux2: Vec<f64> = uroots.iter().map(|r| {
        assert!(r.z.im.abs() < 1e-8 && r.radius < 1e-8 && r.mult == 1);
        r.z.re
    }).collect();
    ux2.sort_by(|a, b| a.partial_cmp(b).unwrap());
    assert_eq!(ux2.len(), 4);
    let max_diff = ux2.iter().zip(pos_sols.iter()).map(|(u, s)| (u - s.1).abs()).fold(0.0f64, f64::max);
    println!("pandroots univariate cross-check: certified={}, 4 simple real positive roots, max|x2_sys - x2_uni|={:.2e}", ucert, max_diff);
    assert!(max_diff < 1e-8, "Mismatch between pandsysroots and pandroots!");
    println!("==> (3, 7, 3) 4-STATE BISTABILITY CERTIFIED (4 positive steady states, 2 stable, 2 unstable)!");
}

fn main() {
    certify_383();
    certify_373();
}
