#!/usr/bin/env bash
# scripts/libtorch-cpu-sdk.sh — a CPU-only LibTorch SDK for the batched parity harnesses.
#
#   eval "$(scripts/libtorch-cpu-sdk.sh)"          # exports TORCHLEAN_LIBTORCH_CPU_HOME (+ installs once)
#   scripts/libtorch-cpu-sdk.sh --path             # print the SDK path only (installs if needed)
#
# `CudaT`'s device ops are `@[extern]` FFI into TorchLean's LibTorch bridge, and the default build
# links TorchLean's "unavailable" backend, so `lake exe ssprc_batched_parity` cannot run at all
# from a plain build. The bridge from a CPU-only SDK runs those ops on the host through ATen's CPU
# kernels — no GPU, no CUDA toolkit — which is what makes the harnesses runnable on a hosted
# runner. The SDK is the `torch/` directory of the CPU pip wheel: this script creates a venv
# under $TORCHLEAN_SDK_DIR (default ~/.cache/torchlean-libtorch-cpu), installs the pinned wheel
# once, and prints the export line. Then:
#
#   lake build -R -K libtorch=true -K libtorch_home="$TORCHLEAN_LIBTORCH_CPU_HOME" \
#              -K torchlean_build_dir=.lake/build ssprc_batched_parity mcm_batched_parity
#   lake exe ssprc_batched_parity && lake exe mcm_batched_parity
#
# `-K torchlean_build_dir=.lake/build` keeps TorchLean in the tree the libraries were already
# built in (only the bridge is new); omit it on a machine that also builds the CUDA flavour, so
# each flavour keeps its own TorchLean tree. The wheel is ~750 MB and needs no toolkit; the
# version is pinned to the oldest release TorchLean's bridge accepts (2.13). `cmake` (>= 3.22) and a
# C++20 compiler must be on PATH for the bridge's build. The compiler is `$TORCHLEAN_CXX`, else
# `$CXX`, else `c++`, and must read a `constinit thread_local` without an init call: GCC 12 or
# later, not GCC 11. Export the variable for the build and the runs alike (e.g.
# `export CXX=g++-12`): `lake exe` rebuilds the bridge.
set -euo pipefail

TORCH_VERSION="${TORCHLEAN_TORCH_VERSION:-2.13.0}"
SDK_DIR="${TORCHLEAN_SDK_DIR:-$HOME/.cache/torchlean-libtorch-cpu}"
VENV="$SDK_DIR/venv-$TORCH_VERSION"

if [ ! -f "$VENV/.installed" ]; then
  # torch wheels need a recent Python, which a host's python3 may not be: prefer the blueprint's
  # pixi-pinned one (blueprint/pixi.lock).
  manifest="$(cd "$(dirname "$0")/.." >/dev/null && pwd)/blueprint/pyproject.toml"
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) plat=linux-64 ;;   Linux-aarch64) plat=linux-aarch64 ;;
    Darwin-arm64) plat=osx-arm64 ;;  Darwin-x86_64) plat=osx-64 ;;
    *) plat=none ;;
  esac
  # python3 only without pixi or on a platform the pixi env does not list; a pixi failure is fatal.
  if command -v pixi >/dev/null 2>&1 && grep -q "^platforms = .*\"$plat\"" "$manifest"; then
    pixi run --manifest-path "$manifest" python -m venv --clear "$VENV" >&2
  else
    python3 -m venv --clear "$VENV" >&2
  fi
  "$VENV/bin/pip" install --quiet --index-url https://download.pytorch.org/whl/cpu "torch==$TORCH_VERSION" >&2
  touch "$VENV/.installed"
fi
home="$("$VENV/bin/python" -c 'import os, torch; print(os.path.dirname(torch.__file__))')" \
  || { echo "!! torch does not import from $VENV; delete it to reinstall" >&2; exit 1; }
[ -f "$home/share/cmake/Torch/TorchConfig.cmake" ] || { echo "!! $home is not a LibTorch SDK" >&2; exit 1; }
[ -e "$home/lib/libtorch_cuda.so" ] && { echo "!! $home is a CUDA SDK, not the CPU-only wheel" >&2; exit 1; }

# TorchLean's bridge reads `extern constinit thread_local` state across translation units. GCC 11
# imports a TLS init function for each read, which the bridge's ABI check then rejects.
cxx="${TORCHLEAN_CXX:-${CXX:-c++}}"
probe="$(mktemp -d)"
trap 'rm -rf "$probe"' EXIT
echo 'struct R; extern constinit thread_local R* r; R* f() { return r; }' > "$probe/p.cpp"
"$cxx" -std=c++20 -fPIC -c "$probe/p.cpp" -o "$probe/p.o" >&2 \
  || { echo "!! $cxx does not compile C++20; set TORCHLEAN_CXX or CXX to a compiler that does" >&2; exit 1; }
if nm "$probe/p.o" | grep -q '_ZTH'; then
  echo "!! $cxx ($("$cxx" -dumpfullversion -dumpversion)) imports a TLS init function for a constinit" >&2
  echo "   thread_local, so TorchLean's ABI check rejects the bridge it builds." >&2
  echo "   Use GCC 12 or later: export CXX=g++-12 for the build and the runs." >&2
  exit 1
fi

case "${1:-}" in
  --path) echo "$home" ;;
  *) echo "export TORCHLEAN_LIBTORCH_CPU_HOME=$home" ;;
esac
