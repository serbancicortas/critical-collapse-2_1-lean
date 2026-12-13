module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeLapseFirstSource

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set GC3 DoubleNull Loc4b

/-- The reciprocal-radius part of the lower-order constant in CTX-PERS#step0
, once the averaged radius is bounded below. -/
theorem ctxPersStep0_reciprocalR_bounds
    {S : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ} {K B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hR : DifferentiableOn ℝ R S)
    (hK : 0 < K) (hB : 0 ≤ B)
    (hlo : ∀ p ∈ S, K⁻¹ ^ 2 ≤ R p)
    (hfirst : ∀ b : Bool, ∀ p ∈ S, |pd S b R p| ≤ B) :
    (∀ p ∈ S, |(R p)⁻¹| ≤ K ^ 2) ∧
      (∀ b : Bool, ∀ p ∈ S,
        |pd S b (fun q => (R q)⁻¹) p| ≤ K ^ 4 * B) := by
  have hKinv : 0 < K⁻¹ := inv_pos.mpr hK
  have hne : ∀ p ∈ S, R p ≠ 0 := by
    intro p hp
    have := hlo p hp
    have : 0 < R p := lt_of_lt_of_le (sq_pos_of_pos hKinv) this
    exact ne_of_gt this
  have hval : ∀ p ∈ S, |(R p)⁻¹| ≤ K ^ 2 := by
    intro p hp
    have hRp := hlo p hp
    have hRpos : 0 < R p := lt_of_lt_of_le (sq_pos_of_pos hKinv) hRp
    rw [abs_of_pos (inv_pos.mpr hRpos)]
    have hh : (K ^ 2)⁻¹ ≤ R p := by
      nlinarith [inv_pow K 2]
    have hi := (one_div_le_one_div hRpos (by positivity : 0 < (K ^ 2)⁻¹)).mpr hh
    simpa [one_div, inv_inv] using hi
  refine ⟨hval, ?_⟩
  intro b p hp
  rw [pd_inv hS hR hne b hp]
  have h1 := hfirst b p hp
  have h2 := hval p hp
  calc
    |(-1 : ℝ) * (pd S b R p * ((R p)⁻¹ * (R p)⁻¹))|
        = |pd S b R p| * |(R p)⁻¹| ^ 2 := by
          simp only [abs_mul, abs_neg, abs_one, one_mul, pow_two]
    _ ≤ B * (K ^ 2) ^ 2 := by gcongr
    _ = K ^ 4 * B := by ring

end CriticalCollapse.CtxSmall2
