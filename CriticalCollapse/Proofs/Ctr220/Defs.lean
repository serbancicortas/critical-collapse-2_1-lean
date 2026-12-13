module

public import CriticalCollapse.Proofs.Ctr220.Kappa
public import CriticalCollapse.Proofs.Znorm186.LevelOne
public import CriticalCollapse.Proofs.GtMisc.Lipschitz

/-!
# GT-CT-MAIN#contraction: source-defined constants

Constants of section 2.3 ("Constants", L.299-L.306 of the file; the node
`GT-CT-MAIN#contraction`, STATEMENT_SOURCE):
`𝔨_K := max(4,|Λ|,K+1)`, `𝔩_K := 4𝔨_K + 2 + 4 C_A K`, `C_X1 := 3700(2C_A+4)𝔨⁴𝔩²` (CTX-X1 (c)),
`δ_{L1}(𝔨) := min(1,(1500𝔨⁵)^{-1/(1-β)})` (CTX-L1).  Nothing here bundles a conclusion.
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set ReadyD179

/-- `𝔨_K := max(4,|Λ|,K+1)` with `K := 9 C_A2 M̂ + 1` ( section 2.3, "Constants"). -/
noncomputable def kK (Λ α Mhat : ℝ) : ℝ :=
  max 4 (max |Λ| (Inv216.ballRadius α Mhat + 1))

/-- `𝔩_K := 4𝔨_K + 2 + 4 C_A K l_1 ≤ 4𝔨 + 2 +
2C_A([F_1']_β + [F_2']_β)` of CTX-X1 L.252), `C_A = 20 + 9/(1-α)` the CTX constant. -/
noncomputable def lK (Λ α Mhat : ℝ) : ℝ :=
  4 * kK Λ α Mhat + 2 + 4 * cA α * Inv216.ballRadius α Mhat

/-- `C_X1(𝔨,𝔩) := 3700 (2 C_A + 4) 𝔨⁴ 𝔩²` (CTX-X1 (c)), evaluated at
`(𝔨_K,𝔩_K)`. -/
noncomputable def cX1 (Λ α Mhat : ℝ) : ℝ :=
  3700 * (2 * cA α + 4) * kK Λ α Mhat ^ 4 * lK Λ α Mhat ^ 2

/-- `δ_{L1}(𝔨) := min(1,(1500 𝔨⁵)^{-1/(1-β)})`, `β = α - ½` (CTX-L1). -/
noncomputable def deltaL1 (α k : ℝ) : ℝ :=
  min 1 ((1500 * k ^ 5) ^ (-(1 / (1 - (α - 1 / 2)))))

theorem kK_ge_four (Λ α Mhat : ℝ) : 4 ≤ kK Λ α Mhat := le_max_left _ _

theorem abs_le_kK (Λ α Mhat : ℝ) : |Λ| ≤ kK Λ α Mhat :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem lK_pos {Λ α Mhat : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hM : 0 ≤ Mhat) :
    0 < lK Λ α Mhat := by
  unfold lK
  have h4 := kK_ge_four Λ α Mhat
  have hc : 0 ≤ cA α := by
    unfold cA
    have : 0 < 1 - α := by linarith [hα.2]
    positivity
  have hK := Inv216.ballRadius_ge_one hα.1 hM
  have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hc) (by linarith : (0:ℝ) ≤ Inv216.ballRadius α Mhat)
  nlinarith

/-- `δ_{X1}(𝔨,𝔩)` is nonincreasing in `𝔩 > 0`. -/
theorem deltaX1_anti {k l l' β : ℝ} (hk : 0 < k) (hl : 0 < l) (hll : l ≤ l') (hβ : β < 1) :
    GtMisc.deltaX1 k l' β ≤ GtMisc.deltaX1 k l β := by
  unfold GtMisc.deltaX1
  refine min_le_min le_rfl (min_le_min le_rfl ?_)
  have hb : (-1 : ℝ) / (1 - β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have h1 : 0 < 16000 * k ^ 4 * l ^ 2 := by positivity
  have h2 : 16000 * k ^ 4 * l ^ 2 ≤ 16000 * k ^ 4 * l' ^ 2 := by gcongr
  exact Real.rpow_le_rpow_of_nonpos h1 h2 hb

end CriticalCollapse.Ctr220
