//! A few checks on the Rust core alone; the full suites (oracle and properties) run through `qmkit_rs` and the
//! wasm build (tests/python, tests/js).

use qmkit_core::{
    evolve1d, evolve2d, packets::FreeGaussian, scatter, solve1d, superpose::Superposition, wells,
    Grid, Grid2D, C64,
};
use std::f64::consts::PI;

#[test]
fn infinite_well_levels() {
    let w = wells::InfiniteWell::new(1.0, 1.0, 1.0).unwrap();
    assert!((w.energy(1).unwrap() - PI * PI / 2.0).abs() < 1e-14);
    assert!(w.energy(0).is_err());
    assert!(wells::InfiniteWell::new(-1.0, 1.0, 1.0).is_err());
}

#[test]
fn finite_well_counts_states() {
    // γ0 = a√(2mV0)/ħ = √20 ≈ 4.47, so ⌈2γ0/π⌉ = 3 bound states.
    let w = wells::FiniteWell::new(10.0, 1.0, 1.0, 1.0).unwrap();
    assert_eq!(w.count(), 3);
    assert!(w.bound_states().windows(2).all(|p| p[0].e < p[1].e));
}

#[test]
fn transform_is_unitary() {
    let g = Grid::periodic(300, 7.5, 0.4).unwrap();
    let psi: Vec<C64> = (0..300)
        .map(|j| C64::new((j as f64 * 0.3).sin(), (j as f64 * 0.11).cos()))
        .collect();
    let phi = g.to_k(&psi).unwrap();
    let back = g.from_k(&phi).unwrap();
    let n2x: f64 = psi.iter().map(|v| v.norm_sqr()).sum::<f64>() * g.dx;
    let n2k: f64 = phi.iter().map(|v| v.norm_sqr()).sum::<f64>() * g.dk;
    assert!((n2x - n2k).abs() < 1e-12 * n2x);
    assert!(psi.iter().zip(&back).all(|(a, b)| (a - b).norm() < 1e-13));
}

#[test]
fn barrier_matches_piecewise() {
    let b = scatter::Barrier::new(2.0, 1.5, 1.0, 1.0).unwrap();
    let p = scatter::Piecewise::new(vec![0.0, 1.5], vec![0.0, 2.0, 0.0], 1.0, 1.0).unwrap();
    for e in [0.3, 1.0, 2.0, 3.7] {
        assert!((b.T(e).unwrap() - p.solve(e).unwrap().T).abs() < 1e-12);
    }
}

#[test]
fn eigen_finds_infinite_well() {
    let g = Grid::dirichlet(999, 0.0, 1.0).unwrap();
    let e = solve1d::eigen(&vec![0.0; 999], &g, 1.0, 1.0, 3).unwrap();
    for (n, en) in e.energies.iter().enumerate() {
        let exact = ((n + 1) as f64 * PI).powi(2) / 2.0;
        assert!((en - exact).abs() < 1e-4 * exact);
    }
}

#[test]
fn split_step_is_exact_for_a_free_packet() {
    let g = Grid::periodic(512, 60.0, 0.0).unwrap();
    let pk = FreeGaussian::new(1.0, -5.0, 2.0, 1.0, 1.0).unwrap();
    let psi0: Vec<C64> = g.x.iter().map(|&x| pk.psi(x, 0.0)).collect();
    let s = evolve1d::SplitStep::new(&g, &vec![0.0; 512], 0.01, 1.0, 1.0, None).unwrap();
    let out = s.step(&psi0, 300).unwrap();
    assert!(g
        .x
        .iter()
        .zip(&out)
        .all(|(&x, v)| (v - pk.psi(x, 3.0)).norm() < 1e-10));
}

#[test]
fn superposition_beats() {
    let w = wells::InfiniteWell::new(1.0, 1.0, 1.0).unwrap();
    let c = [C64::new(1.0, 0.0), C64::new(1.0, 0.0)];
    let s = Superposition::new(w, &c, true).unwrap();
    let period = s.beat_period(1, 2).unwrap();
    assert!((s.mean_x(0.0).unwrap() - s.mean_x(period).unwrap()).abs() < 1e-12);
}

#[test]
fn evolve2d_is_exact_for_a_free_packet() {
    let g = Grid2D::periodic([64, 128], [40.0, 48.0], [0.0, 0.0]).unwrap();
    let px = FreeGaussian::new(1.3, -2.0, 1.5, 1.0, 1.0).unwrap();
    let py = FreeGaussian::new(1.6, 1.0, -1.0, 1.0, 1.0).unwrap();
    let at = |t: f64| {
        let fx: Vec<C64> = g.gx.x.iter().map(|&x| px.psi(x, t)).collect();
        let fy: Vec<C64> = g.gy.x.iter().map(|&y| py.psi(y, t)).collect();
        g.product(&fx, &fy).unwrap()
    };
    let s = evolve2d::SplitStep::new(&g, &vec![0.0; g.size()], 0.02, 1.0, 1.0, None).unwrap();
    let out = s.step(&at(0.0), 50, None).unwrap();
    assert!(at(1.0).iter().zip(&out).all(|(a, b)| (a - b).norm() < 1e-7));
}
