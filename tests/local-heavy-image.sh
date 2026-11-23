#!/bin/sh
# For testing the heavy lane's sandbox where Docker Hub can't be reached: builds a stand-in image from this machine's own
# compiler (gcc, g++, binutils), its GMP, MPFR and FLINT 3 libraries, /bin/sh and python3, tagged as both the C/C++ and
# the Python image. Not used in Actions (which builds the real images from images/). Needs the libflint-dev, libgmp-dev
# and libmpfr-dev packages here.   tests/local-heavy-image.sh
set -eu
root=$(mktemp -d)
mkdir -p "$root/usr/bin" "$root/usr/lib" "$root/tmp" "$root/etc" "$root/opt/runner" "$root/work" "$root/out" "$root/data"
for l in bin lib lib64 sbin; do ln -s "usr/$l" "$root/$l"; done
mkdir -p "$root/usr/lib64" "$root/usr/sbin"
cp -a /usr/lib64/. "$root/usr/lib64/"
cp -a /usr/include "$root/usr/"
cp -a /usr/lib/gcc /usr/lib/x86_64-linux-gnu "$root/usr/lib/"
cp -a /usr/libexec "$root/usr/"
py=$(readlink -f /usr/bin/python3); pyv=$(basename "$py")
cp -a "/usr/lib/$pyv" "$root/usr/lib/"
for b in gcc g++ cc c++ cpp as ld ld.bfd sh dash cat timeout "$pyv" python3; do
  p=$(command -v "$b" || true); [ -n "$p" ] || continue
  cp -aL "$p" "$root/usr/bin/$b"
done
for t in /usr/bin/x86_64-linux-gnu-*; do cp -aL "$t" "$root/usr/bin/" 2>/dev/null || true; done
printf '{"gcc": "%s", "g++": "%s", "gmp": "%s", "mpfr": "%s", "flint": "%s"}\n' \
  "$(gcc --version | head -1)" "$(g++ --version | head -1)" \
  "$(dpkg-query -W -f='${Version}' libgmp-dev | cut -d+ -f1 | cut -d: -f2)" \
  "$(dpkg-query -W -f='${Version}' libmpfr-dev | cut -d- -f1)" \
  "$(dpkg-query -W -f='${Version}' libflint-dev | cut -d- -f1)" > "$root/opt/runner/versions.json"
echo 'runner:x:1000:1000::/tmp:/bin/sh' > "$root/etc/passwd"
chmod 1777 "$root/tmp"
tar -C "$root" -c . | docker import -c 'ENV PATH=/usr/bin:/bin' - lean-runner:c-gcc-flint3
docker tag lean-runner:c-gcc-flint3 lean-runner:python-3.12-flint
rm -rf "$root"
