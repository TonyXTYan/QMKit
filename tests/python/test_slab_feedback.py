"""Planar sound and stationary energy with a noisy filter, on both Python tracks."""

import math

import numpy as np
import pytest


def test_match_the_full_dispersion_at_fixed_areal_density(qm):
    slab = qm.condensate.slab_mode
    for k in (0, 1e-12, 0.25, 1, 3):
        for h in (0.25, 1, 4):
            a = slab(h, h, 2, k, m=0.7, hbar=1.2)
            b = slab(1, 1, 2, -k, m=0.7, hbar=1.2)
            assert a["omega"] == b["omega"]
            assert a["speed"] == b["speed"]
            assert slab(h, h, 2, k, "sine")["mu"] == 3
    assert slab(2, 0, 3, 2)["omega"] == 2
    assert slab(2, 1, 1, 1e-12)["omega"] / 1e-12 == pytest.approx(math.sqrt(0.5))


def test_stationary_noise_and_the_missing_energy(qm):
    moments = qm.feedback.filtered_moments
    for w, g, bandwidth, noise in [(1.2, 0.5, 3, 0.2), (0.2, 0.05, 8, 0.35), (1, 1, 1, 0)]:
        r = moments(w, g, bandwidth, noise, m=2)
        drift = np.array([[0, 1, 0], [-w**2 - g * bandwidth, 0, g * bandwidth], [bandwidth, 0, -bandwidth]])
        drive = np.array([0, -g, 1]) * bandwidth
        C = np.array([[r["xx"], r["xv"], r["xz"]], [r["xv"], r["vv"], r["vz"]], [r["xz"], r["vz"], r["zz"]]])
        np.testing.assert_allclose(drift @ C + C @ drift.T, -noise * np.outer(drive, drive), atol=1e-13)
        assert np.linalg.eigvalsh(C).min() >= 0
        assert r["total"] == pytest.approx(r["inferred"] * (1 + g * bandwidth / (2 * w**2)))
        assert r["kinetic"] == pytest.approx(r["vv"])
        assert r["potential"] == pytest.approx(w**2 * r["xx"])
    assert all(v == 0 for v in moments(1, 1, 1, 0).values())


def test_slab_and_feedback_refuse_nonphysical_inputs(qm):
    slab = dict(height=1, coupling=1, density=1, k=1)
    for bad in (dict(height=0), dict(density=-1), dict(coupling=-1), dict(k=math.nan),
                dict(profile="other"), dict(hbar=math.inf), dict(m=0)):
        with pytest.raises(ValueError):
            qm.condensate.slab_mode(**{**slab, **bad})
    loop = dict(omega=1, gain=1, bandwidth=1, noise=1)
    for bad in (dict(omega=0), dict(gain=0), dict(bandwidth=-1), dict(noise=-1), dict(noise=math.nan), dict(m=math.inf)):
        with pytest.raises(ValueError):
            qm.feedback.filtered_moments(**{**loop, **bad})


def test_slab_avoids_losing_a_representable_sound_or_recoil_frequency(qm):
    slab = qm.condensate.slab_mode
    # The squared speed and the intermediate product hbar*k may be out of range.
    mode = slab(1, 1e-200, 1, 1e-100, m=1e200)
    assert math.isclose(mode["speed"], 1e-200, rel_tol=2e-14)
    assert math.isclose(mode["omega"], 1e-300, rel_tol=2e-14)
    assert math.isclose(slab(1, 0, 1, 1e-100, hbar=1e-250, m=1e-200)["omega"], 5e-251, rel_tol=2e-14)
    assert math.isclose(slab(1, 0, 1, 1e100, hbar=1e280, m=1e300)["omega"], 5e179, rel_tol=2e-14)
    # Even if mu itself rounds to zero, mu/m may still set a measurable speed.
    assert math.isclose(slab(1, 1e-200, 1e-200, 0, m=1e-200)["speed"], 1e-100, rel_tol=2e-14)


def test_slab_rounds_only_after_combining_sound_and_recoil(qm):
    # Each contribution is 3/8 of the smallest positive double. Their norm exceeds half.
    k = 2.0**-537
    mode = qm.condensate.slab_mode(1, 9 * k / 64, k, -k, hbar=0.75)
    assert mode["omega"] == math.ulp(0.0)


def test_slab_overlap_uses_double_precision_for_numpy_scalars(qm):
    height = np.float32(1e-39)
    mode = qm.condensate.slab_mode(height, height, 1, 1)
    assert mode["overlap"] == 1 / float(height)
    assert mode["planar"] == 1


def test_feedback_energies_do_not_depend_on_rounded_covariances(qm):
    moments = qm.feedback.filtered_moments
    r = moments(1e-100, 1, 1, 2e-200, m=1e200)
    assert math.isclose(r["inferred"], 1e-200, rel_tol=2e-14)
    assert math.isclose(r["potential"], 5e-201, rel_tol=2e-14)
    # The displacement variance is below range but the velocity variance is one.
    r = moments(1e200, 1e-200, 1, 2e-200, m=1e200)
    assert math.isclose(r["vv"], 1, rel_tol=2e-14)
    assert math.isclose(r["total"], 1e200, rel_tol=2e-14)
    # Both contributions to vv round to zero before multiplication by the mass.
    r = moments(1e-100, 1e-100, 1e-100, 2e-100, m=1e200)
    assert math.isclose(r["kinetic"], 1e-200, rel_tol=2e-14)
    assert math.isclose(r["total"], 1.5e-200, rel_tol=2e-14)
