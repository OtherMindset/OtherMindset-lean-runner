#!/bin/sh
# Runs every test case through the checks and compares with tests/expected.json. Usage: tests/run-cases.sh [case ...]
cd "$(dirname "$0")/.." && exec python3 tests/run_cases.py "$@"
