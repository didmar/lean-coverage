#!/usr/bin/env sh
set -eu

REPO="${LEAN_COVERAGE_REPO:-https://github.com/didmar/lean-coverage.git}"
REF="${LEAN_COVERAGE_REF:-main}"
INSTALL_DIR="${LEAN_COVERAGE_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/lean-coverage}"
BIN_DIR="${PREFIX:-$HOME/.local/bin}"

for cmd in git elan lake; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "Error: required command '$cmd' not found in PATH." >&2
    exit 1
  fi
done

echo "Installing lean-coverage (${REF}) into ${INSTALL_DIR}..."

if [ -d "$INSTALL_DIR/.git" ]; then
  git -C "$INSTALL_DIR" fetch --depth 1 origin "$REF"
  git -C "$INSTALL_DIR" checkout -f FETCH_HEAD
else
  mkdir -p "$(dirname "$INSTALL_DIR")"
  rm -rf "$INSTALL_DIR"
  git clone --depth 1 --branch "$REF" "$REPO" "$INSTALL_DIR"
fi

echo "Building lean-coverage..."
(
  cd "$INSTALL_DIR"
  unset LEAN_PATH LAKE_HOME LAKE_CACHE_DIR
  lake build lean-coverage
)

mkdir -p "$BIN_DIR"
WRAPPER="${BIN_DIR}/lean-coverage"
cat > "$WRAPPER" <<EOF
#!/usr/bin/env sh
export LEAN_COVERAGE_HOME="${INSTALL_DIR}"
exec "${INSTALL_DIR}/.lake/build/bin/lean-coverage" "\$@"
EOF
chmod +x "$WRAPPER"

echo "Installed lean-coverage to ${WRAPPER}"
case ":${PATH}:" in
  *":${BIN_DIR}:"*) ;;
  *)
    echo "Note: ${BIN_DIR} is not in your PATH. Add this to your shell profile:"
    echo "  export PATH=\"${BIN_DIR}:\$PATH\""
    ;;
esac
