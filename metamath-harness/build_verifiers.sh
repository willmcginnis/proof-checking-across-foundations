#!/usr/bin/env bash
# metamath-harness copy 1.0.0 (2026-11-29): the script with which milestone M1 was met on 2026-10-15.
# build_verifiers.sh WORK_DIR — fetch and build the six Metamath verifiers that metamath/set.mm's own CI runs
# (.github/workflows/verifiers.yml), plus set.mm itself at a pinned commit.
# set.mm itself is pinned to the commit below.

SETMM_REV=405ce8897374f337393b19d25a128fdc52210fec   # set.mm 2026-10-11 (#5532); full sha: GitHub fetches by full sha only
JDK11_TGZ=zulu11.90.205-ca-jdk11.0.32.1-linux_x64.tar.gz   # what actions/setup-java gives for zulu 11 (2026-10)
die() { printf 'build_verifiers: %s\n' "$*" >&2; exit 2; }
log() { printf '[%s] %s\n' "$(date -u +%FT%TZ)" "$*"; }
(( $# == 1 )) || die "usage: $0 WORK_DIR"
work=$1; mkdir -p "$work/bin" || die "cannot create $work"; cd "$work" || die "cannot cd $work"
export PATH="$work/bin:$HOME/.cargo/bin:$PATH"
status=0
step() { local name=$1; shift; log "== $name"; if "$@"; then log "   ok: $name"; else log "   FAILED: $name"; status=1; fi; }

get_setmm() {
  [[ -d set.mm/.git ]] || git init -q set.mm || return 1
  git -C set.mm remote get-url origin >/dev/null 2>&1 || git -C set.mm remote add origin https://github.com/metamath/set.mm
  # one commit only (about 33 MB); never fall back to the full history (measured: over 9 GB)
  if [[ $(git -C set.mm rev-parse -q --verify HEAD 2>/dev/null) != "$SETMM_REV" ]]; then
    git -C set.mm fetch -q --depth 1 origin "$SETMM_REV" || return 1
    git -C set.mm checkout -q --detach FETCH_HEAD || return 1
  fi
  log "   set.mm at $(git -C set.mm rev-parse HEAD)"
}
build_checkmm() {
  curl -sSfL -o checkmm.cpp https://github.com/EricSchmidt-119/checkmm/raw/master/checkmm.cpp && g++ -O2 -o bin/checkmm checkmm.cpp
}
build_metamath_exe() {
  [[ -d metamath-exe ]] || git clone -q --depth 1 https://github.com/metamath/metamath-exe || return 1
  log "   metamath-exe at $(git -C metamath-exe rev-parse HEAD)"
  gcc -O2 -o bin/metamath metamath-exe/src/*.c -lm
}
build_smetamath() { cargo install -q smetamath --vers 3.0.0 --root "$work" >/dev/null 2>&1; }
build_knife() {
  [[ -d metamath-knife ]] || git clone -q --depth 1 https://github.com/metamath/metamath-knife || return 1
  log "   metamath-knife at $(git -C metamath-knife rev-parse HEAD)"
  ( cd metamath-knife && cargo build -q --release ) && ln -sf "$work/metamath-knife/target/release/metamath-knife" bin/metamath-knife
}
build_mmj2() {
  mkdir -p mmj2/macros && cd mmj2 || return 1
  curl -sSfL -o mmj2.jar https://github.com/digama0/mmj2/raw/master/mmj2jar/mmj2.jar || return 1
  local m; for m in definitionCheck init showDiscouraged; do
    curl -sSfL -o "macros/$m.js" "https://github.com/digama0/mmj2/raw/master/mmj2jar/macros/$m.js" || return 1; done
  cd "$work"
}
build_java11() {  # set.mm's CI runs mmj2 on Zulu JDK 11: its macros need the Nashorn JavaScript engine, gone after JDK 14
  [[ -x jdk11/bin/java ]] && return 0
  curl -sSfL -o "$JDK11_TGZ" "https://cdn.azul.com/zulu/bin/$JDK11_TGZ" || return 1
  log "   $JDK11_TGZ sha256 $(sha256sum "$JDK11_TGZ" | cut -d' ' -f1)"
  mkdir -p jdk11 && tar -xzf "$JDK11_TGZ" -C jdk11 --strip-components=1 && rm -f "$JDK11_TGZ"
}
build_mmverify() {
  curl -sSfL -o mmverify.py https://raw.githubusercontent.com/david-a-wheeler/mmverify.py/master/mmverify.py || return 1
  sed -E '/^ *vprint\(/d' mmverify.py > bin/mmverify.faster.py && chmod a+x bin/mmverify.faster.py   # as set.mm's CI does
}

step "set.mm @ $SETMM_REV" get_setmm
step checkmm build_checkmm
step metamath.exe build_metamath_exe
step smetamath build_smetamath
step metamath-knife build_knife
step "Zulu JDK 11" build_java11
step mmj2 build_mmj2
step mmverify.py build_mmverify
log "versions:"; { checkmm 2>&1 | head -n 2; echo exit | metamath 2>&1 | head -n 1; smetamath --version 2>&1; metamath-knife --version 2>&1; "$work/jdk11/bin/java" -version 2>&1 | head -n 1; } | sed 's/^/   /'
exit "$status"
