"""Every Python test runs once per track: `qmkit` (Python) and `qmkit_rs` (Rust through PyO3).

Set QMKIT_TRACKS=qmkit or QMKIT_TRACKS=qmkit_rs to run one. A track that cannot be imported is skipped, unless
QMKIT_STRICT=1 (tools/check_all.sh sets it), when it fails.
"""

import importlib
import os
import pathlib
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

TRACKS = os.environ.get("QMKIT_TRACKS", "qmkit,qmkit_rs").split(",")


@pytest.fixture(params=TRACKS, scope="session")
def qm(request):
    try:
        return importlib.import_module(request.param)
    except ImportError as exc:
        if os.environ.get("QMKIT_STRICT") == "1":
            raise
        pytest.skip(f"{request.param} is not built: {exc}")
