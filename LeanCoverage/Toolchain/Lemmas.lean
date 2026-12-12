import LeanCoverage.Toolchain.Defs

namespace LeanCoverage.Toolchain

/-! ## sanitizeToolchain

The runner-cache directory is named after the analyzed project's
`lean-toolchain`, which is untrusted input: the sanitized name must be a
single, non-special path component. -/

theorem sanitizeToolchainChar_ne_slash (c : Char) : sanitizeToolchainChar c ≠ '/' := by
  unfold sanitizeToolchainChar
  split
  · next h =>
    intro hc; subst hc
    revert h; decide
  · decide

theorem sanitizeToolchainChars_no_slash (cs : List Char) :
    '/' ∉ sanitizeToolchainChars cs := by
  dsimp only [sanitizeToolchainChars]
  have hmap : '/' ∉ cs.map sanitizeToolchainChar := by
    simp only [List.mem_map, not_exists, not_and]
    intro x _ hx
    exact sanitizeToolchainChar_ne_slash x hx
  split
  · simp only [List.mem_cons]
    rintro (h | h)
    · exact absurd h (by decide)
    · exact hmap h
  · exact hmap

/-- Never empty, `.`, `..`, or any other all-dots name. -/
theorem sanitizeToolchainChars_not_all_dots (cs : List Char) :
    (sanitizeToolchainChars cs).all (· == '.') = false := by
  dsimp only [sanitizeToolchainChars]
  split
  · simp
  · next h => simpa using h

theorem sanitizeToolchain_safe (tc : String) :
    '/' ∉ (sanitizeToolchain tc).toList ∧
    (sanitizeToolchain tc).toList.all (· == '.') = false := by
  -- The `toList ∘ String.mk` round trip has no common lemma across toolchains:
  -- `simp` proves it up to 4.25; from 4.36 `String.mk` is a deprecated def
  -- equal to `String.ofList`, which `toList_ofList` covers.
  have h : (sanitizeToolchain tc).toList = sanitizeToolchainChars tc.toList := by
    first
      | simp [sanitizeToolchain]; done
      | exact String.toList_ofList
  rw [h]
  exact ⟨sanitizeToolchainChars_no_slash _, sanitizeToolchainChars_not_all_dots _⟩

theorem sanitizeToolchain_standard :
    sanitizeToolchain "leanprover/lean4:v4.36.0" = "leanprover_lean4_v4.36.0" := by native_decide
theorem sanitizeToolchain_dotdot : sanitizeToolchain ".." = "_.." := by native_decide

/-! ## extractVersion -/

theorem extractVersion_standard :
    Toolchain.extractVersion "leanprover/lean4:v4.36.0\n" = "4.36.0" := by native_decide

theorem extractVersion_bare :
    Toolchain.extractVersion "4.25.0" = "4.25.0" := by native_decide

theorem extractVersion_vPrefix :
    Toolchain.extractVersion "v4.25.0-rc1" = "4.25.0-rc1" := by native_decide

end LeanCoverage.Toolchain
