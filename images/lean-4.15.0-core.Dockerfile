# Lean 4.15.0, core only (the P vs NP files), with lean4checker v4.15.0 for the kernel replay.
# Built with network access; every build then runs from it with none.
FROM mirror.gcr.io/library/ubuntu:24.04 AS fetch
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd git && rm -rf /var/lib/apt/lists/*
ARG LEAN_URL=https://github.com/leanprover/lean4/releases/download/v4.15.0/lean-4.15.0-linux.tar.zst
ARG LEAN_SHA256=af71a2569a9f68337de2434829b3008cd8e32c436e9cb6bd8c84a2c2ba3585c9
RUN curl -fsSL -o /tmp/lean.tar.zst "$LEAN_URL" && echo "$LEAN_SHA256  /tmp/lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 && rm /tmp/lean.tar.zst
ENV PATH=/opt/lean/bin:$PATH
# lean4checker, tag v4.15.0 (commit be02a474), built against this toolchain.
RUN git clone -q https://github.com/leanprover/lean4checker /tmp/lean4checker && cd /tmp/lean4checker \
 && git checkout -q be02a4748128f9bf6a192f4c3b000464f99b062f && test "$(cat lean-toolchain)" = "leanprover/lean4:v4.15.0" \
 && lake build lean4checker && cp .lake/build/bin/lean4checker /opt/lean/bin/ && rm -rf /tmp/lean4checker
COPY lean/Report-v4.15.lean /opt/runner/Report-v4.15.lean
RUN echo /opt/lean/lib/lean > /opt/runner/lean_path && lean --version | tee /opt/runner/lean_version \
 && chmod -R a+rX,a-w /opt

# The image the builds run in: the toolchain, the checker and the runner's script, nothing to fetch with.
FROM mirror.gcr.io/library/ubuntu:24.04
# (The modes were set in the fetch stage and COPY keeps them; a chmod here would store everything twice.)
COPY --from=fetch /opt /opt
ENV PATH=/opt/lean/bin:/usr/bin:/bin
USER 1000:1000
