#!/bin/sh
# For testing the sandbox where Docker Hub can't be reached: builds a minimal image from this machine's own libc,
# coreutils and curl plus an unpacked Lean toolchain, tagged like the real image. Not used in Actions.
#   tests/local-image.sh KEY LEAN_DIR [EXTRA_TOOL ...]
set -eu
key=$1; lean=$2; shift 2
root=$(mktemp -d)
mkdir -p "$root/opt/runner" "$root/tmp" "$root/etc" "$root/usr/bin" "$root/bin" "$root/job" "$root/out" "$root/checks"
cp -a "$lean" "$root/opt/lean"
for t in "$@"; do cp "$t" "$root/opt/lean/bin/"; done
cp "$(dirname "$0")/../lean/"*.lean "$root/opt/runner/"
echo /opt/lean/lib/lean > "$root/opt/runner/lean_path"
for b in /usr/bin/timeout /usr/bin/cat /usr/bin/curl /bin/sh "$root"/opt/lean/bin/lean "$root"/opt/lean/bin/lean*checker; do
  case "$b" in "$root"*) ;; *) cp "$b" "$root$b";; esac
  ldd "$b" | grep -v "$root" | grep -o '/[^ ]*' | while read -r lib; do mkdir -p "$root$(dirname "$lib")"; cp -L "$lib" "$root$lib"; done
done
for lib in /lib/x86_64-linux-gnu/libnss_dns.so.2 /lib/x86_64-linux-gnu/libresolv.so.2; do [ -e "$lib" ] && cp -L "$lib" "$root$lib" || true; done
echo 'runner:x:1000:1000::/tmp:/bin/sh' > "$root/etc/passwd"
chmod 1777 "$root/tmp"
tar -C "$root" -c . | docker import -c 'ENV PATH=/opt/lean/bin:/usr/bin:/bin' - "lean-runner:$key"
rm -rf "$root"
