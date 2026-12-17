# Lean 4.36.0-rc2 with Mathlib master at commit 2bf9a6d77818e92a0c37587f1102cc7eddd296f2 (its lean-toolchain is
# leanprover/lean4:v4.36.0-rc2), from Mathlib's prebuilt cache. The Yang–Mills table's Lean files were built on it.
# The toolchain ships leanchecker for the kernel replay. Built with network access; builds then run with none.
FROM mirror.gcr.io/library/ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd git && rm -rf /var/lib/apt/lists/*
ARG LEAN_URL=https://github.com/leanprover/lean4/releases/download/v4.36.0-rc2/lean-4.36.0-rc2-linux.tar.zst
ARG LEAN_SHA256=0a0a3208617e9eab92f1041efa83ad94d405e69d172fb654a62dbfa9fbc5313b
RUN curl -fsSL -o /tmp/lean.tar.zst "$LEAN_URL" && echo "$LEAN_SHA256  /tmp/lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 && rm /tmp/lean.tar.zst \
 && chmod -R a+rX,a-w /opt/lean
ENV PATH=/opt/lean/bin:$PATH
ARG MATHLIB=2bf9a6d77818e92a0c37587f1102cc7eddd296f2
# One layer: fetch, unpack the cache, confirm nothing needs rebuilding, record the search path, drop the downloads,
# and make everything readable by the build user but writable by nobody. (The modes are set in this same layer: a
# chmod in a later layer would copy all of Mathlib a second time.)
RUN git clone -q --filter=blob:none https://github.com/leanprover-community/mathlib4 /opt/mathlib && cd /opt/mathlib \
 && git checkout -q "$MATHLIB" && test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0-rc2" \
 && lake exe cache get \
 && lake build --no-build Mathlib \
 && mkdir -p /opt/runner && lake env printenv LEAN_PATH > /opt/runner/lean_path \
 && git rev-parse HEAD > /opt/runner/mathlib_commit \
 && rm -rf /root/.cache /opt/mathlib/.git /opt/mathlib/.lake/packages/*/.git \
 && chmod -R a+rX,a-w /opt/mathlib
COPY lean/Report.lean /opt/runner/Report.lean
COPY lean/ReportImports.lean /opt/runner/ReportImports.lean
RUN lean --version | tee /opt/runner/lean_version && test -x /opt/lean/bin/leanchecker \
 && apt-get purge -y curl git && apt-get autoremove -y && rm -rf /var/lib/apt/lists/* \
 && chmod -R a+rX,a-w /opt/runner \
 && setpriv --reuid=1000 --regid=1000 --clear-groups test -r /opt/mathlib/.lake/build/lib/lean/Mathlib.olean
ENV PATH=/opt/lean/bin:/usr/bin:/bin
USER 1000:1000
