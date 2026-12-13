module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- The k-families of P65-BONDI-DIFFS section 0, L.10–11: three gamma
orders, two positive gammabar orders, two positive scalar orders, and
the radial null scalar derivative. -/
inductive KFamily where
  | gamma (i : Fin 3)
  | gammabar (j : Fin 2)
  | scalar (j : Fin 2)
  | radialNull
  deriving DecidableEq

/-- Source weights k_f, P65-BONDI-DIFFS section 0, L.10–11. The stored
gammabar/scalar index j=0,1 represents source order j+1=1,2. -/
def KFamily.weight : KFamily → ℝ
  | .gamma i => 2 + (i : ℕ)
  | .gammabar j | .scalar j => (j : ℕ) + 1
  | .radialNull => 2

/-- The source multiplier lambda_f, P65-BONDI-DIFFS section 0, L.9:
one for geometric fields and 1-epsilon for scalar fields. -/
def KFamily.scale (eps : ℝ) : KFamily → ℝ
  | .gamma _ | .gammabar _ => 1
  | .scalar _ | .radialNull => 1 - eps

/-- The source-defined Bondi k-family, pulled back to a double-null chart,
P65-BONDI-DIFFS section 0 and arXiv v1 L.954–957. Each radial derivative
uses the landed within-domain radial operator; n phi is partialU. -/
noncomputable def KFamily.value (q : KFamily) (D : Set (ℝ × ℝ))
    (Omega2 r phi : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  match q with
  | .gamma i => (BdBondi.radial D r)^[i.val] (bondiGamma D Omega2 r)
  | .gammabar j => (BdBondi.radial D r)^[j.val + 1] (bondiGammabar D r)
  | .scalar j => (BdBondi.radial D r)^[j.val + 1] phi
  | .radialNull => BdBondi.radial D r (partialU D phi)

/-- Graph node BD-K, source weight range (P65-BONDI-DIFFS section 2.4). -/
theorem weight_bounds (q : KFamily) : 1 ≤ q.weight ∧ q.weight ≤ 4 := by
  cases q with
  | gamma i => fin_cases i <;> norm_num [KFamily.weight]
  | gammabar j => fin_cases j <;> norm_num [KFamily.weight]
  | scalar j => fin_cases j <;> norm_num [KFamily.weight]
  | radialNull => norm_num [KFamily.weight]

/-- Graph nodes BD-DEC/BD-B: the source scale has modulus at most one
(P65-BONDI-DIFFS sections 2.1 and 2.4). -/
theorem scale_abs_le_one (q : KFamily) {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    |q.scale eps| ≤ 1 := by
  cases q <;> simp only [KFamily.scale]
  all_goals try norm_num
  all_goals exact abs_le.mpr ⟨by linarith, by linarith⟩


end CriticalCollapse.MiscBGB
