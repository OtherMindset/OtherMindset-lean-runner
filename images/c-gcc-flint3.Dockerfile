# The C and C++ image for the heavy lane (site build 1122m): gcc and g++ with GMP, MPFR and FLINT 3 (which includes
# Arb), from Ubuntu 24.04's packages. It only compiles and runs: the containers have no network, a read-only root and
# no capabilities (runner.py run_box). The versions are recorded at build time in /opt/runner/versions.json, and each
# result carries them, with the compile command.
FROM mirror.gcr.io/library/ubuntu:24.04
RUN apt-get update \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends gcc g++ libc6-dev libgmp-dev libmpfr-dev libflint-dev \
 && rm -rf /var/lib/apt/lists/* \
 && mkdir -p /opt/runner \
 && printf '{"gcc": "%s", "g++": "%s", "gmp": "%s", "mpfr": "%s", "flint": "%s"}\n' \
      "$(gcc --version | head -1)" "$(g++ --version | head -1)" \
      "$(dpkg-query -W -f='${Version}' libgmp-dev | cut -d+ -f1 | cut -d: -f2)" \
      "$(dpkg-query -W -f='${Version}' libmpfr-dev | cut -d- -f1)" \
      "$(dpkg-query -W -f='${Version}' libflint-dev | cut -d- -f1)" > /opt/runner/versions.json \
 && (id -u 1000 >/dev/null 2>&1 && userdel -r "$(id -un 1000)" || true) \
 && useradd -u 1000 -m runner
USER 1000
