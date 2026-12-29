#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${PYTHON:-}" ]; then
    for interpreter in python3.14 python3.13 python3.12 python3.11 python3.10 python3; do
        if command -v "$interpreter" >/dev/null 2>&1; then
            PYTHON=$interpreter
            break
        fi
    done
fi
: "${PYTHON:?Python 3.10 or later is required}"
exec "$PYTHON" -IB verifiers/verify_theorem_u.py verifiers/certificates.json.gz verifiers/graphs "${JOBS:-4}"
