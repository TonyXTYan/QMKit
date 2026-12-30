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
