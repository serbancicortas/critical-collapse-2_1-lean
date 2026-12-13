module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse.Abel2

open Real

/-- Graph node BD-MON: if
`0 < |u_ε| ≤ |u| ≤ 1` and `0 ≤ m ≤ q` (real exponents), then
`|u_ε|^q ≤ |u_ε|^m |u|^{q−m}`. -/
theorem bdMon_powerMonotone (uε u m q : ℝ) (h0 : 0 < |uε|) (hle : |uε| ≤ |u|) (_h1 : |u| ≤ 1)
    (_hm : 0 ≤ m) (hmq : m ≤ q) :
    |uε| ^ q ≤ |uε| ^ m * |u| ^ (q - m) := by
  have hsplit : |uε| ^ q = |uε| ^ m * |uε| ^ (q - m) := by
    rw [← rpow_add h0]; ring_nf
  rw [hsplit]
  gcongr
