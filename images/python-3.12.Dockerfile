# The Python image for the Long Table runner (site build 1117o; key python-3.12-flint since python-flint was added,
# so the site's RUNNER_TOOLCHAINS changes and Python runs that failed for a missing module are queued again). It only runs: the container has no network, a
# read-only root and no capabilities (runner.py run_box). The libraries are the mathematical ones the site allows.
FROM mirror.gcr.io/library/python:3.12-slim
RUN pip install --no-cache-dir sympy==1.13.3 numpy==2.1.3 mpmath==1.3.0 python-flint==0.9.0 \
 && useradd -u 1000 -m runner
USER 1000
