module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36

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

/-- Graph node BD-R (BDFAM-CLOSE section 2.1): projection of the source
S2-C0 conclusion, preserving its uniform constant and all strip points.
`S` is the closed strip in the epsilon chart. -/
theorem bdR_of_inputs {S : Set (ℝ × ℝ)} {r ru gbar : ℝ × ℝ → ℝ}
    (hS2C0 : ∃ Cr Cru Cg : ℝ, 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧
      ∀ p ∈ S, Cr⁻¹ * |p.1| ≤ r p ∧ r p ≤ Cr * |p.1| ∧
        |ru p| ≤ Cru ∧ |gbar p| ≤ Cg) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ p ∈ S,
      Cr⁻¹ * |p.1| ≤ r p ∧ r p ≤ Cr * |p.1| := by
  obtain ⟨Cr, Cru, Cg, hr, _, _, h⟩ := hS2C0
  exact ⟨Cr, hr, fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩⟩

/-- Graph node BD-SLOPE, combined-bound helper (BDFAM-CLOSE section 2.6):
U^(-12) estimates give K=20 and the previous K=100 conclusion, retaining
a separately supplied U^(-8) radial-null row. The source wrapper in
Slope.lean derives that background row from primitive derivative bounds.
`e` and `b` are the within-domain outgoing derivatives in the two charts. -/
theorem bdSlope_of_inputs {S : Set (ℝ × ℝ)}
    {e b : KFamily → ℝ × ℝ → ℝ}
    (hU : ∀ p ∈ S, 0 < |p.1| ∧ |p.1| ≤ 1)
    (hCombinedSlopes : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      (∀ q, |e q p| + |b q p| ≤ C * |p.1| ^ (-12 : ℝ)) ∧
      |e .radialNull p| + |b .radialNull p| ≤ C * |p.1| ^ (-8 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      (∀ q, |e q p| + |b q p| ≤ C * |p.1| ^ (-20 : ℝ)) ∧
      (∀ q, |e q p| + |b q p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
      |e .radialNull p| + |b .radialNull p| ≤ C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hCombinedSlopes
  refine ⟨C, hC, fun p hp => ⟨?_, ?_, (h p hp).2⟩⟩
  · intro q
    exact ((h p hp).1 q).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hU p hp).1 (hU p hp).2 (by norm_num)) hC.le)
  · intro q
    exact ((h p hp).1 q).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hU p hp).1 (hU p hp).2 (by norm_num)) hC.le)

/-- Graph node BD-AT0 (P65-BONDI-DIFFS section 2.3): combining the
epsilon endpoint predecessor with the reviewed background endpoint half.
Both premises retain a single constant for all k-families and all u. -/
theorem bdAt0_of_inputs {I : Set ℝ} {fe f : KFamily → ℝ → ℝ}
    (hS2At0E : ∃ Ce : ℝ, 0 < Ce ∧ ∀ u ∈ I, ∀ q,
      |fe q u| ≤ Ce * |u| ^ (-q.weight))
    (hBackgroundEndpoint : ∃ Cb : ℝ, 0 < Cb ∧ ∀ u ∈ I, ∀ q,
      |f q u| ≤ Cb * |u| ^ (-q.weight)) :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ u ∈ I, ∀ q,
      |fe q u| + |f q u| ≤ C8 * |u| ^ (-q.weight) := by
  obtain ⟨Ce, he, he'⟩ := hS2At0E
  obtain ⟨Cb, hb, hb'⟩ := hBackgroundEndpoint
  refine ⟨Ce + Cb, add_pos he hb, fun u hu q => ?_⟩
  calc
    _ ≤ Ce * |u| ^ (-q.weight) + Cb * |u| ^ (-q.weight) :=
      add_le_add (he' u hu q) (hb' u hu q)
    _ = _ := by ring

end CriticalCollapse.BdFam
