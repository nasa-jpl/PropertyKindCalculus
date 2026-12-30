#!/usr/bin/env bash

set -euo pipefail

lake update --keep-toolchain
(cd review; lake update --keep-toolchain)
(cd blueprint; lake update --keep-toolchain)
(cd linked-equations; lake update --keep-toolchain)
(cd tools/sbvr; lake update --keep-toolchain)
(cd tools/review; lake update --keep-toolchain)
