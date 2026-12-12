import LeanCoverage.Cli.Defs

namespace LeanCoverage

/-! ## parseFloat? -/

theorem parseFloat_leading_zero_frac : (parseFloat? "0.05" == some 0.05) = true := by native_decide
theorem parseFloat_frac : (parseFloat? "0.85" == some 0.85) = true := by native_decide
theorem parseFloat_whole : (parseFloat? "1" == some 1.0) = true := by native_decide
theorem parseFloat_trailing_dot : (parseFloat? "1.").isNone = true := by native_decide
theorem parseFloat_leading_dot : (parseFloat? ".5").isNone = true := by native_decide
theorem parseFloat_empty : (parseFloat? "").isNone = true := by native_decide
theorem parseFloat_two_dots : (parseFloat? "1.2.3").isNone = true := by native_decide
theorem parseFloat_negative : (parseFloat? "-0.1").isNone = true := by native_decide
theorem parseFloat_percent : (parseFloat? "80%").isNone = true := by native_decide
theorem parseFloat_exponent : (parseFloat? "1e-1").isNone = true := by native_decide

/-! ## splitEqArg -/

theorem splitEqArg_simple : splitEqArg "--format=json" = some ("--format", "json") := by native_decide
theorem splitEqArg_value_keeps_eq :
    splitEqArg "--project=/a=b" = some ("--project", "/a=b") := by native_decide
theorem splitEqArg_no_eq : splitEqArg "--strict" = none := by native_decide
theorem splitEqArg_empty_value : splitEqArg "--project=" = some ("--project", "") := by native_decide

/-! ## parseArgs -/

theorem parseArgs_default_excludes :
    (match parseArgs [] with
     | .ok (.run c) => c.excludeLiterals && c.excludeSyntaxDefs && c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_both :
    (match parseArgs ["--no-exclude", "syntax, deprecated"] with
     | .ok (.run c) => !c.excludeSyntaxDefs && !c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_literals :
    (match parseArgs ["--no-exclude", "literals"] with
     | .ok (.run c) => !c.excludeLiterals && c.excludeSyntaxDefs && c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_eq_form :
    (match parseArgs ["--no-exclude=deprecated"] with
     | .ok (.run c) => c.excludeSyntaxDefs && !c.excludeDeprecated
     | _ => false) = true := by native_decide

theorem parseArgs_testModule :
    (match parseArgs ["--test-module", "A.*, B", "--test-module=C"] with
     | .ok (.run c) => c.testPatterns == #["A.*", "B", "C"]
     | _ => false) = true := by native_decide

theorem parseArgs_noExclude_invalid :
    (match parseArgs ["--no-exclude", "numbers"] with
     | .error _ => true
     | _ => false) = true := by native_decide

theorem parseArgs_help :
    (match parseArgs ["--help"] with | .ok .showHelp => true | _ => false) = true := by rfl

theorem parseArgs_version :
    (match parseArgs ["--version"] with | .ok .showVersion => true | _ => false) = true := by rfl

theorem parseArgs_strict :
    (match parseArgs ["--strict", "--format", "json"] with
     | .ok (.run cfg) => cfg.strict && cfg.format == .json
     | _ => false) = true := by native_decide

theorem parseArgs_invalidFormat :
    (match parseArgs ["--format", "xml"] with | .error _ => true | _ => false) = true := by native_decide

theorem parseArgs_invalidMinCoverage :
    (match parseArgs ["--min-coverage", "80%"] with | .error _ => true | _ => false) = true := by native_decide

theorem parseArgs_minDefCoverage :
    (match parseArgs ["--min-def-coverage", "0.8"] with
     | .ok (.run cfg) => cfg.minDefCoverage.isSome
     | _ => false) = true := by native_decide

theorem parseArgs_invalidMinDefCoverage :
    (match parseArgs ["--min-def-coverage", "1.5"] with | .error _ => true | _ => false) = true := by native_decide

end LeanCoverage
