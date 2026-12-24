//! Cross-language QMKit benchmark: native `qmkit-core`.
use std::env;
use std::f64::consts::PI;
use std::process::Command;
use std::time::Instant;

use qmkit_core::bragg::{Pulse, Shape, Tone};
use qmkit_core::evolve1d::SplitStep as Split1;
use qmkit_core::evolve2d::SplitStep as Split2;
use qmkit_core::fluid::{self, Gas, Vortex};
use qmkit_core::packets::FreeGaussian;
use qmkit_core::scatter::Piecewise;
use qmkit_core::{solve1d, solve2d, Grid, Grid2D, C64};

fn median(values: &[f64]) -> f64 {
    let mut ordered = values.to_vec();
    ordered.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = ordered.len() / 2;
    if ordered.len() % 2 == 1 {
        ordered[mid]
    } else {
        0.5 * (ordered[mid - 1] + ordered[mid])
    }
}

fn json_num(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        panic!("nonfinite {x}");
    }
}

struct Row {
    case: &'static str,
    params: String,
    samples: Vec<f64>,
    check: String,
}

fn measure<T, F, C>(rows: &mut Vec<Row>, case: &'static str, params: String, warmups: usize, repeats: usize, mut run: F, check: C)
where
    F: FnMut() -> T,
    C: Fn(&T) -> String,
{
    for _ in 0..warmups {
        let _ = run();
    }
    let mut samples = Vec::new();
    let mut out = None;
    for _ in 0..repeats {
        let start = Instant::now();
        out = Some(run());
        samples.push(start.elapsed().as_secs_f64() * 1e3);
    }
    rows.push(Row {
        case,
        params,
        samples,
        check: check(out.as_ref().unwrap()),
    });
}

fn gaussian(x: f64, t: f64, sigma: f64, x0: f64, k: f64) -> C64 {
    let z = C64::new(1.0, t / (2.0 * sigma * sigma));
    let pref = (2.0 * PI * sigma * sigma).powf(-0.25) / z.sqrt();
    let dx = x - x0 - k * t;
    pref * (-dx * dx / (4.0 * sigma * sigma * z) + C64::new(0.0, k * (x - x0 - k * t / 2.0))).exp()
}

fn wave_check(psi: &[C64], exact: &[C64], measure: f64) -> String {
    let mut err = 0.0;
    let mut norm = 0.0;
    for (a, b) in psi.iter().zip(exact) {
        err += (a - b).norm_sqr();
        norm += a.norm_sqr();
    }
    format!("{{\"l2\": {}, \"norm\": {}}}", json_num((err * measure).sqrt()), json_num(norm * measure))
}

fn packet(grid: &Grid, sigma: f64, x0: f64, k0: f64, t: f64) -> Vec<C64> {
    let packet = FreeGaussian::new(sigma, x0, k0, 1.0, 1.0).unwrap();
    grid.x.iter().map(|&x| {
        let _ = packet;
        gaussian(x, t, sigma, x0, k0)
    }).collect()
}

fn main() {
    let repeats: usize = env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let warmups: usize = env::args().nth(2).and_then(|s| s.parse().ok()).unwrap_or(2);
    assert!(repeats >= 1 && warmups >= 1);
    let mut rows = Vec::new();

    for n in [64, 128, 256, 512, 1024] {
        let grid = Grid::periodic(n, 32.0, 0.0).unwrap();
        let psi0 = packet(&grid, 0.6, -4.0, 5.0, 0.0);
        let exact = packet(&grid, 0.6, -4.0, 5.0, 1.0);
        let v = vec![0.0; n];
        measure(&mut rows, "free1d", format!("{{\"n\": {n}, \"dt\": 0.01, \"steps\": 100}}"), warmups, repeats, || {
            Split1::new(&grid, &v, 0.01, 1.0, 1.0, None, 0.0).unwrap().step(&psi0, 100).unwrap()
        }, |value| wave_check(value, &exact, grid.dx));
    }

    {
        let grid = Grid::periodic(512, 20.0, 0.0).unwrap();
        let psi0: Vec<C64> = grid.x.iter().map(|&x| C64::new(PI.powf(-0.25) * (-x * x / 2.0).exp(), 0.0)).collect();
        let exact: Vec<C64> = psi0.iter().map(|z| z * C64::new(0.0, -1.0).exp()).collect();
        let v: Vec<f64> = grid.x.iter().map(|&x| 0.5 * x * x).collect();
        for steps in [10, 20, 40, 80, 160] {
            let dt = 2.0 / steps as f64;
            measure(&mut rows, "harmonic1d_time", format!("{{\"n\": 512, \"dt\": {dt}, \"steps\": {steps}}}"), warmups, repeats, || {
                Split1::new(&grid, &v, dt, 1.0, 1.0, None, 0.0).unwrap().step(&psi0, steps).unwrap()
            }, |value| wave_check(value, &exact, grid.dx));
        }
    }

    for n in [32, 64, 128, 256] {
        let grid = Grid2D::periodic([n, n], [24.0, 24.0], [0.0, 0.0]).unwrap();
        let mut psi0 = vec![C64::new(0.0, 0.0); n * n];
        let mut exact = psi0.clone();
        for i in 0..n {
            for j in 0..n {
                psi0[i * n + j] = gaussian(grid.gx.x[i], 0.0, 0.7, -3.0, 2.0) * gaussian(grid.gy.x[j], 0.0, 0.8, 1.0, -1.0);
                exact[i * n + j] = gaussian(grid.gx.x[i], 1.0, 0.7, -3.0, 2.0) * gaussian(grid.gy.x[j], 1.0, 0.8, 1.0, -1.0);
            }
        }
        let v = vec![0.0; n * n];
        measure(&mut rows, "free2d", format!("{{\"n\": {n}, \"dt\": 0.025, \"steps\": 40}}"), warmups, repeats, || {
            Split2::new(&grid, &v, 0.025, 1.0, 1.0, None, None).unwrap().step(&psi0, 40, None).unwrap()
        }, |value| wave_check(value, &exact, grid.da()));
    }

    for n in [63, 127, 255, 511, 1023] {
        let grid = Grid::dirichlet(n, 0.0, 1.0).unwrap();
        let v = vec![0.0; n];
        let continuum: Vec<f64> = (1..=3).map(|k| (PI * k as f64).powi(2) / 2.0).collect();
        measure(&mut rows, "eigen1d_box", format!("{{\"n\": {n}, \"count\": 3}}"), warmups, repeats, || {
            solve1d::eigen(&v, &grid, 1.0, 1.0, 3).unwrap()
        }, |value| {
            let rel = value.energies.iter().zip(&continuum).map(|(a, b)| (a / b - 1.0).abs()).fold(0.0, f64::max);
            format!("{{\"energy0\": {}, \"rel\": {}}}", json_num(value.energies[0]), json_num(rel))
        });
    }

    for n in [12, 24, 48, 72] {
        let grid = Grid2D::periodic([n, n], [3.0, 2.0], [0.0, 0.0]).unwrap();
        let v = vec![0.0; n * n];
        let mut continuum = Vec::new();
        for i in 1..n {
            for j in 1..n {
                continuum.push((PI * i as f64 / 3.0).powi(2) / 2.0 + (PI * j as f64 / 2.0).powi(2) / 2.0);
            }
        }
        continuum.sort_by(|a, b| a.partial_cmp(b).unwrap());
        continuum.truncate(6);
        measure(&mut rows, "eigen2d_box", format!("{{\"n\": {n}, \"count\": 6}}"), warmups, repeats, || {
            solve2d::eigen(&v, &grid, None, 1.0, 1.0, 6).unwrap()
        }, |value| {
            let rel = value.energies.iter().zip(&continuum).map(|(a, b)| (a / b - 1.0).abs()).fold(0.0, f64::max);
            format!("{{\"energy0\": {}, \"rel\": {}}}", json_num(value.energies[0]), json_num(rel))
        });
    }

    let width = 1.3;
    let mut energies = Vec::new();
    for _ in 0..20 {
        energies.extend_from_slice(&[0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0]);
    }
        let expected: Vec<f64> = energies.iter().map(|&energy: &f64| {
        let z = energy - 1.0;
        if z == 0.0 {
            1.0 / (1.0 + width * width / 2.0)
        } else {
            let w = (2.0 * z.abs()).sqrt() * width;
            let v = if z < 0.0 { w.sinh() } else { w.sin() };
            1.0 / (1.0 + v * v / (4.0 * energy * z.abs()))
        }
    }).collect();
    measure(&mut rows, "rectangular_barrier", format!("{{\"energies\": {}, \"height\": 1, \"width\": {width}}}", energies.len()), warmups, repeats, || {
        let barrier = Piecewise::new(vec![0.0, width], vec![0.0, 1.0, 0.0], 1.0, 1.0).unwrap();
        energies.iter().map(|&e| barrier.solve(e).unwrap()).collect::<Vec<_>>()
    }, |out| {
        let max_abs = out.iter().zip(&expected).map(|(s, e)| (s.T - e).abs()).fold(0.0, f64::max);
        let flux = out.iter().map(|s| (s.T + s.R - 1.0).abs()).fold(0.0, f64::max);
        format!("{{\"T\": {}, \"max_abs\": {}, \"flux\": {}}}", json_num(out[5].T), json_num(max_abs), json_num(flux))
    });

    let p_ref = 0.88335341101115;
    for step in [0.1, 0.05, 0.025, 0.0125, 0.00625] {
        measure(&mut rows, "bragg_square", format!("{{\"order\": 1, \"rabi\": 4, \"width\": 0.8, \"offset\": 0.13, \"step\": {step}}}"), warmups, repeats, || {
            Pulse::new(1, 4.0, 0.8, Shape::Square, step, 3.0, vec![Tone::WHOLE]).unwrap().amplitudes(0.13, 0.4).unwrap()
        }, |out| {
            let i = out.0.iter().position(|&m| m == 1).unwrap();
            let transfer = out.1[i].norm_sqr();
            format!("{{\"transfer\": {}, \"abs_err\": {}}}", json_num(transfer), json_num((transfer - p_ref).abs()))
        });
    }

    for (n, steps) in [(128, 80), (256, 80)] {
        let grid = Grid2D::periodic([n, n], [n as f64, n as f64], [0.0, 0.0]).unwrap();
        let gas = Gas::new(&grid, 1.0, 1.0, 1.0, 1.0).unwrap();
        let side = 0.89 * n as f64;
        let walls = fluid::walls(&grid, side, 5.0, 1.0).unwrap();
        let still0: Vec<C64> = walls.iter().map(|&v| C64::new((1.0 - v).max(0.0).sqrt(), 0.0)).collect();
        let still = gas.settle(&still0, &walls, 4.0).unwrap();
        let vortices: Vec<Vortex> = (0..48).map(|i| {
            let place = |by: f64| ((((i as f64 + 0.5) * by) % 1.0) - 0.5) * 0.9 * side;
            Vortex { x: place(0.7548776662466927), y: place(0.5698402909980532), sign: if i % 2 == 1 { 1 } else { -1 } }
        }).collect();
        let psi = gas.settle(&gas.imprint(&still, &vortices, side).unwrap(), &walls, 2.0).unwrap();
        measure(&mut rows, "fluid_evolve", format!("{{\"n\": {n}, \"dt\": 0.25, \"steps\": {steps}}}"), warmups, repeats, || {
            Split2::new(&grid, &walls, 0.25, 1.0, 1.0, None, None).unwrap().with_push(1.0).unwrap().step(&psi, steps, None).unwrap()
        }, |value| {
            let energy = gas.energy(value, Some(&walls)).unwrap();
            let vortices = gas.vortices(value, None).unwrap().len();
            let norm = value.iter().map(|z| z.norm_sqr()).sum::<f64>() * grid.da();
            format!("{{\"energy\": {}, \"vortices\": {}, \"norm\": {}}}", json_num(energy), vortices, json_num(norm))
        });
        let evolved = Split2::new(&grid, &walls, 0.25, 1.0, 1.0, None, None).unwrap().with_push(1.0).unwrap().step(&psi, steps, None).unwrap();
        measure(&mut rows, "fluid_spectra", format!("{{\"n\": {n}}}"), warmups, repeats, || {
            gas.spectra(&evolved, None).unwrap()
        }, |out| {
            format!(
                "{{\"sound\": {}, \"vortical\": {}, \"rings\": {}}}",
                json_num(out.sound.iter().sum()),
                json_num(out.vortical.iter().sum()),
                out.k.len()
            )
        });
    }

    let revision = Command::new("git").args(["rev-parse", "HEAD"]).output().ok().and_then(|o| String::from_utf8(o.stdout).ok()).map(|s| s.trim().to_string());
    println!("{{");
    println!("  \"schema\": 2,");
    println!("  \"track\": \"qmkit-core\",");
    println!("  \"source_revision\": {},", revision.map(|s| format!("\"{s}\"")).unwrap_or("null".into()));
    println!("  \"runtime\": \"rustc\",");
    println!("  \"warmups\": {warmups},");
    println!("  \"repeats\": {repeats},");
    println!("  \"rows\": [");
    for (i, row) in rows.iter().enumerate() {
        let samples = row.samples.iter().map(|x| json_num(*x)).collect::<Vec<_>>().join(", ");
        let comma = if i + 1 == rows.len() { "" } else { "," };
        println!("    {{\"case\": \"{}\", \"params\": {}, \"samples_ms\": [{samples}], \"median_ms\": {}, \"min_ms\": {}, \"max_ms\": {}, \"spread_ms\": {}, \"check\": {}}}{comma}",
            row.case, row.params, json_num(median(&row.samples)), json_num(row.samples.iter().cloned().fold(f64::INFINITY, f64::min)),
            json_num(row.samples.iter().cloned().fold(0.0, f64::max)), json_num(row.samples.iter().cloned().fold(0.0, f64::max) - row.samples.iter().cloned().fold(f64::INFINITY, f64::min)),
            row.check);
    }
    println!("  ]");
    println!("}}");
}
