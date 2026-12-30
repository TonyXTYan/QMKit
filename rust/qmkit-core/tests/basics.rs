//! A few checks on the Rust core alone; the full suites (oracle and properties) run through `qmkit_rs` and the
//! wasm build (tests/python, tests/js).

use qmkit_core::{
    bell, cavity, density, evolve1d, evolve2d, fluid, fock, hubbard, hydrogen, levels, lindblad,
    matrix, packets::FreeGaussian, phase_space, qubit, scatter, solve1d, spin,
    superpose::Superposition, wells, zeno, Grid, Grid2D, C64,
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
fn integral_needs_a_value_for_each_point() {
    let g = Grid::dirichlet(9, 0.0, 1.0).unwrap();
    assert!((g.integrate(&[1.0; 9]).unwrap() - 0.9).abs() < 1e-14);
    assert!(g.integrate(&[1.0; 8]).is_err() && g.integrate(&[1.0; 10]).is_err());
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
    let s = evolve1d::SplitStep::new(&g, &vec![0.0; 512], 0.01, 1.0, 1.0, None, 0.0).unwrap();
    let out = s.step(&psi0, 300).unwrap();
    assert!(g
        .x
        .iter()
        .zip(&out)
        .all(|(&x, v)| (v - pk.psi(x, 3.0)).norm() < 1e-10));
}

#[test]
fn split_step_rejects_wrong_lengths() {
    let g = Grid::periodic(4, 4.0, 0.0).unwrap();
    let v = [0.0; 4];
    let mask = [0.5; 4];
    let stepper = evolve1d::SplitStep::new(&g, &v, 0.01, 1.0, 1.0, Some(&mask), 0.0).unwrap();
    for n in [3, 5] {
        let bad = vec![0.0; n];
        assert!(evolve1d::SplitStep::new(&g, &bad, 0.01, 1.0, 1.0, None, 0.0).is_err());
        assert!(evolve1d::SplitStep::new(&g, &v, 0.01, 1.0, 1.0, Some(&bad), 0.0).is_err());
        assert!(stepper.step(&vec![C64::new(1.0, 1.0); n], 1).is_err());
    }
    let got = stepper.step(&[C64::new(1.0, 1.0); 4], 2).unwrap();
    assert!(got
        .iter()
        .all(|z| (z - C64::new(0.25, 0.25)).norm() < 1e-12));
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
    let s = evolve2d::SplitStep::new(&g, &vec![0.0; g.size()], 0.02, 1.0, 1.0, None, None).unwrap();
    let out = s.step(&at(0.0), 50, None).unwrap();
    assert!(at(1.0).iter().zip(&out).all(|(a, b)| (a - b).norm() < 1e-7));
}

#[test]
fn gaps_end_at_the_same_time_for_all_orders() {
    for bits in 0..32 {
        let (mut short, mut long, mut time) = (3, 2, 0);
        for i in 0..5 {
            let step = fluid::next_gap(short, long, bits & (1 << i) != 0);
            time += step.gap;
            (short, long) = (step.short, step.long);
            assert_eq!(time + short + 2 * long, 7);
            assert_eq!(short + long, 4 - i);
        }
        assert_eq!(time, 7);
        assert_eq!(fluid::next_gap(short, long, true).gap, 0);
    }
    assert_eq!(fluid::next_gap(0, u32::MAX, false).long, u32::MAX - 1);
}

#[test]
fn vortex_links_need_a_unique_nearest_candidate_in_both_directions() {
    let at = |x| fluid::Vortex { x, y: 0., sign: 1 };
    let (a, b) = ([at(0.)], [at(-1.), at(1.)]);
    assert!(fluid::nearest(&a, &b, 1., None).unwrap().links.is_empty());
    assert!(fluid::nearest(&b, &a, 1., None).unwrap().links.is_empty());
    let c = [b[0], b[1], at(9.5)];
    let box_size = Some([10., 4.]);
    let found = fluid::nearest(&a, &c, 1., box_size).unwrap();
    assert_eq!(found.before, [3]);
    assert_eq!(found.after, [1, 1, 1]);
    assert_eq!(
        found.links,
        [fluid::Link {
            i: 0,
            j: 2,
            dx: -0.5,
            dy: 0.
        }]
    );
    assert!(fluid::link(&a, &c, 1., box_size).unwrap().links.is_empty());
}

#[test]
fn phase_winding_orients_paths_and_stops_at_a_mask() {
    let pattern = [-2.4, -0.8, 2.4, 0.8];
    let mut phases = pattern.repeat(5);
    let lines = fluid::worldlines(&phases, [2, 2, 5], false).unwrap();
    let mut forward: Vec<_> = (0..5).map(|t| [0.5, 0.5, t as f64]).collect();
    assert_eq!(lines.paths, [forward.clone()]);
    forward.reverse();
    let reversed = fluid::worldlines(
        &phases.iter().map(|p| -p).collect::<Vec<_>>(),
        [2, 2, 5],
        false,
    )
    .unwrap();
    assert_eq!(reversed.paths, [forward]);
    phases[8] = f64::NAN;
    let clipped = fluid::worldlines(&phases, [2, 2, 5], false).unwrap();
    assert_eq!(clipped.masked, [[0, 0, 1], [0, 0, 2]]);
    assert_eq!(clipped.paths, [&lines.paths[0][..2], &lines.paths[0][3..]]);
}

#[test]
fn a_pair_can_appear_and_disappear_between_equal_pictures() {
    // Zeros of (x−1)² + (t−1)² − 1/4 + i(y−1/2) form a circle in space and time.
    let mut phases = Vec::new();
    for t in [-1., 0., 1.] {
        for y in [-0.5_f64, 0.5] {
            for x in [-1., 0., 1.] {
                phases.push(y.atan2(x * x + t * t - 0.25));
            }
        }
    }
    let sparse = [&phases[..6], &phases[12..]].concat();
    assert!(fluid::worldlines(&sparse, [3, 2, 2], false)
        .unwrap()
        .paths
        .is_empty());
    let lines = fluid::worldlines(&phases, [3, 2, 3], false).unwrap();
    assert_eq!(
        lines.paths,
        [vec![
            [0.5, 0.5, 1.],
            [1., 0.5, 0.5],
            [1.5, 0.5, 1.],
            [1., 0.5, 1.5],
            [0.5, 0.5, 1.],
        ]]
    );
}

#[test]
fn a_pair_can_cross_a_periodic_seam() {
    // Centre the circle on x = 0. Wrapping y gives a second circle of opposite winding.
    let mut phases = Vec::new();
    for t in [-1., 0., 1.] {
        for y in [-0.5_f64, 0.5, 0.5] {
            for x in [0., 1., -1.] {
                phases.push(y.atan2(x * x + t * t - 0.25));
            }
        }
    }
    let lines = fluid::worldlines(&phases, [3, 3, 3], true).unwrap();
    assert_eq!(lines.paths.len(), 2);
    for (path, y) in lines.paths.iter().zip([0.5, 2.5]) {
        assert_eq!(path.len(), 5);
        assert_eq!(path.first(), path.last());
        assert!(path.contains(&[0., y, 0.5]));
        assert!(path.contains(&[2.5, y, 1.]));
    }
}

#[test]
fn ambiguous_cells_do_not_assign_partners() {
    let mut half = [0.; 8];
    half[0] = PI - 5e-13;
    let multiple = [-2., -2., -2., -2., 0., 2., 2., 0.];
    for phases in [half, multiple] {
        let lines = fluid::worldlines(&phases, [2, 2, 2], false).unwrap();
        assert_eq!(lines.ambiguous, [[0, 0, 0]]);
        assert!(lines.paths.is_empty());
    }
    assert!(fluid::worldlines(&[f64::INFINITY; 8], [2, 2, 2], false).is_err());
    assert!(fluid::worldlines(&[4.; 8], [2, 2, 2], false).is_err());
    assert!(fluid::worldlines(&half, [2, 2, 2], true).is_err());
    assert!(fluid::worldlines(&half, [2, 2, usize::MAX], false).is_err());
}

#[test]
fn vortex_pair_rotates_around_its_midpoint() {
    for sign in [-1.0, 1.0] {
        let pair = fluid::vortex_pair(5.0, -2.0, 3.0, -2.0, sign * 2.0 * PI, PI).unwrap();
        assert_eq!((pair.distance, pair.omega), (2.0, sign / 2.0));
        assert!((pair.x1 - 4.0).abs() < 1e-14 && (pair.x2 - 4.0).abs() < 1e-14);
        assert!((pair.y1 + 2.0 - sign).abs() < 1e-14 && (pair.y2 + 2.0 + sign).abs() < 1e-14);
    }
    assert!(fluid::vortex_pair(0.0, 0.0, 0.0, 0.0, 1.0, 1.0).is_err());
    let tiny = fluid::vortex_pair(1e200, 0.0, 0.0, 0.0, 1.0, 1.0).unwrap();
    assert!((tiny.y1 * 1e200 - 0.5 / PI).abs() < 1e-15);
}

#[test]
fn fluid_bogoliubov_mode_at_half_the_density_noise() {
    let grid = Grid2D::periodic([8, 8], [8.0, 8.0], [0.0, 0.0]).unwrap();
    let gas = fluid::Gas::new(&grid, 0.9, 1.2, 0.8, 1.1).unwrap();
    let mode = gas
        .bogoliubov(2.0 / (3.0_f64.sqrt() * gas.healing))
        .unwrap();
    assert!((mode.u.powi(2) - mode.v.powi(2) - 1.0).abs() < 1e-14);
    assert!((mode.structure - 0.5).abs() < 1e-14);
    assert!((mode.v.powi(2) - 0.125).abs() < 1e-14);
    assert!(gas.bogoliubov(0.0).is_err());
}

#[test]
fn a_whole_flux_quantum_is_a_change_of_gauge() {
    // A packet that never comes near the tube: with one quantum it is the free one times e^{iθ}.
    let g = Grid2D::periodic([64, 64], [32.0, 32.0], [0.0, 0.0]).unwrap();
    let px = FreeGaussian::new(1.2, -7.0, 0.5, 1.0, 1.0).unwrap();
    let py = FreeGaussian::new(1.2, 0.0, 1.0, 1.0, 1.0).unwrap();
    let fx: Vec<C64> = g.gx.x.iter().map(|&x| px.psi(x, 0.0)).collect();
    let fy: Vec<C64> = g.gy.x.iter().map(|&y| py.psi(y, 0.0)).collect();
    let psi = g.product(&fx, &fy).unwrap();
    let turn: Vec<C64> = (0..g.size())
        .map(|q| C64::from_polar(1.0, g.gy.x[q % 64].atan2(g.gx.x[q / 64])))
        .collect();
    let zero = vec![0.0; g.size()];
    let [ax, ay] = evolve2d::flux_tube(&g, 1.0, 0.5, [0.0, 0.0], 1.0).unwrap();
    let run = |a, psi: &[C64]| {
        let s = evolve2d::SplitStep::new(&g, &zero, 0.02, 1.0, 1.0, None, a).unwrap();
        s.step(psi, 50, None).unwrap()
    };
    let free = run(None, &psi);
    let start: Vec<C64> = psi.iter().zip(&turn).map(|(p, w)| p * w).collect();
    let tube = run(Some([&ax, &ay]), &start);
    let worst = (0..g.size())
        .map(|q| (tube[q] - free[q] * turn[q]).norm())
        .fold(0.0, f64::max);
    assert!(worst < 1e-3, "{worst}");
}

#[test]
fn demo_physics_landmarks() {
    let h = hydrogen::Hydrogen::new(1.0, 1.0, 1.0, 1.0).unwrap();
    assert!((h.energy(2).unwrap() + 0.125).abs() < 1e-15);
    let z = h.position_matrix([2, 1, 0], [1, 0, 0]).unwrap()[2].re;
    assert!((z - 128.0 * 2f64.sqrt() / 243.0).abs() < 1e-12);
    assert!((qubit::rabi(1.0, 0.0, std::f64::consts::PI) - 1.0).abs() < 1e-15);
    let q = std::f64::consts::FRAC_PI_4;
    let e = [(0.0, q), (0.0, 3.0 * q), (2.0 * q, q), (2.0 * q, 3.0 * q)]
        .map(|(a, b)| bell::correlation(a, b, 1.0).unwrap());
    assert!((bell::chsh(e) - 8f64.sqrt()).abs() < 1e-12);
    let cat = phase_space::Cat::new(C64::new(1.5, 0.0), 0.0, 0.1, 1.0, 1.0, 1.0).unwrap();
    assert!((cat.purity(0.0) - 1.0).abs() < 1e-12 && cat.purity(3.0) < 0.7);
}

#[test]
fn high_states_do_not_vanish() {
    // Where a Gaussian, a factorial or a power alone is 0 or infinite. The values are mpmath's, with 60 digits or more.
    let near = |got: f64, want: f64| assert!((got / want - 1.0).abs() < 1e-11, "{got}, not {want}");
    let ho = wells::Harmonic::new(1.0, 1.0, 1.0).unwrap();
    near(ho.psi(1000, 40.0), 0.17225052073279227);
    near(ho.psi(5000, -70.25), -0.001140600349468579);
    let h = hydrogen::Hydrogen::new(1.0, 1.0, 1.0, 1.0).unwrap();
    for (n, l, r, want) in [
        (100, 99, 1e4, 2.3747727337966815e-6),
        (400, 399, 1.6e5, 5.2483759432948115e-8),
    ] {
        near(h.radial(n, l, &[r]).unwrap()[0], want);
    }
    for (l, m, u, want) in [
        (2500, 900, 0.93, -0.45980766206068064),
        (3000, -1000, 0.94, -1.1119164334222027),
    ] {
        near(h.polar(l, m, &[u]).unwrap()[0], want);
    }
    // A state with many nodes swings fast.
    near(h.r_matrix(400, 4, 400, 4).unwrap(), 239990.0);
}

#[test]
fn slow_decays_and_close_looks_keep_their_digits() {
    // Where the rate, or what one look finds gone, is lost beside 1. The values are mpmath's, with 80 digits.
    let near = |got: f64, want: f64| assert!((got / want - 1.0).abs() < 1e-11, "{got}, not {want}");
    let decay = |rate, width, detuning| zeno::Decay::new(rate, width, detuning).unwrap();
    near(decay(1e-12, 1.0, 0.0).amplitude(1e12).re, 0.606530659712785);
    near(
        decay(1e-9, 2.0, -3000.0).survival(5e15),
        0.10836813025204759,
    );
    near(
        decay(1e-12, 1.0, 0.0).watched_rate(1.0).unwrap(),
        3.678794411714619e-13,
    );
    near(
        decay(1.0, 1.0, 5.0).watched_rate(1e-7).unwrap(),
        4.999999833333237e-8,
    );
}

#[test]
fn beat_weight_needs_the_joint_moment() {
    let vacuum = fock::beat_weight(0.0, 0.0, 0.0).unwrap();
    assert_eq!(
        (vacuum.weight, vacuum.intensity, vacuum.offset),
        (0.0, 0.25, 0.25)
    );
    assert_eq!(fock::beat_weight(0.5, 0.5, 0.5).unwrap().weight, 1.0);
    assert_eq!(fock::beat_weight(0.5, 0.5, 0.0).unwrap().weight, 0.5);
    assert!(fock::beat_weight(1.0, 0.0, 0.5).is_err());
    assert!(fock::beat_weight(f64::MAX, f64::MAX, f64::MAX).is_err());
    for n in [f64::from_bits(1), f64::MAX] {
        let beat = fock::beat_weight(n, n, 0.0).unwrap();
        assert_eq!(beat.weight, n);
        assert_eq!(beat.offset, 0.25);
    }
}

#[test]
fn small_systems_landmarks() {
    let real = |v: &[f64]| -> Vec<C64> { v.iter().map(|&x| C64::new(x, 0.0)).collect() };
    let y = [0.0, -1.0, 1.0, 0.0].map(|v| C64::new(0.0, v));
    assert!((matrix::eigh(&y).unwrap().values[1] - 1.0).abs() < 1e-15);
    let half = density::reduce(&real(&[2.0, 1.0, 1.0, 2.0]), &[2, 2], &[0]).unwrap();
    assert!((density::entropy(&half, 2.0).unwrap() - 0.4689955935892812).abs() < 1e-14);
    let (none, lower) = (real(&[0.0; 4]), fock::lower(2).unwrap());
    let drive = real(&[0.5, 0.5, 0.5, -0.5]);
    let still = lindblad::steady(&drive, std::slice::from_ref(&lower), 1.0).unwrap();
    assert!((still[3].re - 1.0 / 7.0).abs() < 1e-12 && still[1].im > 0.0);
    assert!(lindblad::steady(&none, &[real(&[1.0, 0.0, 0.0, -1.0])], 1.0).is_err());
    let mut draws = [0.7, 0.4, 0.0].into_iter();
    let mut random = || draws.next().unwrap_or(f64::NAN);
    let start = real(&[1.0, 1.0]);
    let run = lindblad::trajectory(&none, &[lower], &start, &[0.5, 1.0], &mut random, 1.0).unwrap();
    assert!(run.clicks.len() == 1 && (run.clicks[0].t + 0.4f64.ln()).abs() < 1e-14);
    assert!((run.states[0][1].norm_sqr() - 1.0 / (1.0 + 0.5f64.exp())).abs() < 1e-14);
    // With 0 drawn there is no click, however little is left of the norm.
    let quiet = lindblad::trajectory(
        &none,
        &[fock::lower(2).unwrap()],
        &real(&[0.0, 1.0]),
        &[700.0, 5000.0],
        &mut || 0.0,
        1.0,
    )
    .unwrap();
    assert!(
        quiet.clicks.is_empty()
            && quiet
                .states
                .iter()
                .all(|s| (s[1].norm() - 1.0).abs() < 1e-12)
    );
    let both = real(&[0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
    let out = fock::beam_splitter(&both, &[3, 3], std::f64::consts::FRAC_PI_4, 0.0).unwrap();
    assert!(out.psi[4].norm() < 1e-15 && (out.psi[2].norm_sqr() - 0.5).abs() < 1e-14);
    let atom = cavity::JaynesCummings::new(1.0, 0.0, 1.0).unwrap();
    let light = fock::coherent(C64::new(4.0, 0.0), 80).unwrap().psi;
    assert!((atom.excited(&light, &[8.0]).unwrap()[0] - 0.5000004704416).abs() < 1e-12);
}

#[test]
fn condensates_levels_and_sites_landmarks() {
    let grid = Grid::periodic(256, 24.0, 0.0).unwrap();
    let v: Vec<f64> = grid.x.iter().map(|x| x * x / 2.0).collect();
    let c = solve1d::condensate(&v, &grid, 10.0, 1.0, 1.0).unwrap();
    assert!((c.mu - 3.10724309).abs() < 1e-8 && (c.energy - 1.94712722).abs() < 1e-8);
    let spin = spin::matrices(1.0).unwrap();
    assert!((spin[0][1].re - 0.5f64.sqrt()).abs() < 1e-15 && spin[1][1].im < 0.0);
    let mut sweep = |t: f64| [t, 0.5, 0.5, -t].map(|v| C64::new(v, 0.0)).to_vec();
    let start = [C64::new(1.0, 0.0), C64::new(0.0, 0.0)];
    let end = levels::evolve(&mut sweep, &start, &[20.0], 1.0, -20.0, None).unwrap();
    assert!((end[0][0].norm_sqr() - 0.4785264192).abs() < 1e-8);
    // From a late start the steps are shorter than what the clock can tell apart, and still have to add up (issue 60).
    let (late, mut left) = (1.7e9, 5000);
    let mut coupled = |_: f64| {
        left -= 1;
        assert!(left > 0, "no end to the steps");
        [0.0, 1.0, 1.0, 0.0].map(|v| C64::new(v, 0.0)).to_vec()
    };
    let times = [late + 2f64.powi(-22), late + 1e-6, late + 2e-5, late + 1e-3];
    assert!(levels::evolve(&mut coupled, &start, &times[..2], 1.0, late, None).is_ok());
    let states = levels::evolve(&mut coupled, &start, &times, 1.0, late, None).unwrap();
    for (state, t) in states.iter().zip(times) {
        assert!((state[1].im + (t - late).sin()).abs() < 1e-15);
    }
    assert!(levels::evolve(&mut coupled, &start, &[2.0], 1.0, 1.0, Some(1e-17)).is_err());
    // Nor does a start long ago blur what is short now.
    let mut begins = |t: f64| {
        let v = f64::from(u8::from(t > 0.0));
        [0.0, v, v, 0.0].map(|v| C64::new(v, 0.0)).to_vec()
    };
    let states = levels::evolve(&mut begins, &start, &[0.0, 1.0], 1.0, -1e16, None).unwrap();
    assert!(states[0] == start && (states[1][1].im + 1f64.sin()).abs() < 1e-14);
    let mut cross = |x: f64| [x, 0.0, 0.0, -x].map(|v| C64::new(v, 0.0)).to_vec();
    let lines = levels::follow(&mut cross, &[-1.0, -0.3, 0.4, 1.0]).unwrap();
    assert!(lines[3].values == [1.0, -1.0]);
    let row = hubbard::Chain::new(2, 2, 1.0, 4.0, false, 1.0).unwrap();
    let low = row.ground();
    assert!((low.energy - (2.0 - 8f64.sqrt())).abs() < 1e-14);
    assert!(hubbard::Chain::new(9, 9, 1.0, 0.0, false, 1.0).is_err());
    assert!(
        (hubbard::lobe(&[2f64.sqrt() - 1.0], 1).unwrap()[0] - (3.0 - 8f64.sqrt())).abs() < 1e-15
    );
}

#[test]
fn slab_sound_and_filtered_velocity() {
    use qmkit_core::condensate::{slab_mode, AxialProfile};
    use qmkit_core::feedback::filtered_moments;
    let a = slab_mode(2.0, 2.0, 1.0, -1.0, AxialProfile::Periodic, 1.0, 1.0).unwrap();
    let b = slab_mode(1.0, 1.0, 1.0, 1.0, AxialProfile::Periodic, 1.0, 1.0).unwrap();
    assert_eq!(a.omega, b.omega);
    let q = filtered_moments(a.omega, 0.5, 3.0, 0.2, 1.0).unwrap();
    assert!((q.total / q.inferred - 1.6).abs() < 1e-14);
    assert!(slab_mode(0.0, 1.0, 1.0, 0.0, AxialProfile::Sine, 1.0, 1.0).is_err());
    assert!(filtered_moments(a.omega, 0.5, f64::INFINITY, 1.0, 1.0).is_err());

    let tiny = slab_mode(1., 1e-200, 1., 1e-100, AxialProfile::Periodic, 1e200, 1.).unwrap();
    assert!((tiny.speed / 1e-200 - 1.).abs() < 2e-14);
    assert!((tiny.omega / 1e-300 - 1.).abs() < 2e-14);
    let k = 2f64.powi(-537);
    let edge = slab_mode(1., 9. * k / 64., k, -k, AxialProfile::Periodic, 1., 0.75).unwrap();
    assert_eq!(edge.omega, f64::from_bits(1));
    let r = filtered_moments(1e-100, 1., 1., 2e-200, 1e200).unwrap();
    assert!((r.inferred / 1e-200 - 1.).abs() < 2e-14);
    assert!((r.potential / 5e-201 - 1.).abs() < 2e-14);
}
