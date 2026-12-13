module

public import CriticalCollapse.Proofs.P66ExtA.Taylor
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Source P66-BOOTSTRAP §0.2 and §1.4: the full natural outgoing-data
exterior rectangle, in the renormalized outgoing coordinate. -/
def exteriorRectangle (a b W : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 W

/-- Graph nodes P66-APP and
P:exterior-region-epsilon-proposition#extra-commutation-c3
(P66-BOOTSTRAP §1.4, §2.12, §4.1): combine the full C2 pointwise export,
the full P52P-TOP export and the ingoing P66-B asymptotics. The resulting
single constant is independent of the rectangle endpoints and width.
This is the size assembly for a fixed admissible actual instance; existence
of the uniform family of such instances is still an upstream obligation. -/
theorem exteriorSize_of_inputs {a b W q Λ CH CP CT CB : ℝ}
    (hW : W ≤ 1) (hCH : 0 < CH) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT) (hCB : 0 ≤ CB)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hGeneralizedAuxBootstrap :
      IsDoubleNullSolution 2 Λ (exteriorRectangle a b W) Ω r φ ∧
      ∀ p ∈ exteriorRectangle a b W,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (exteriorRectangle a b W) r p ∧
        partialV (exteriorRectangle a b W) r p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ r p ∧ r p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (exteriorRectangle a b W) r p ∧
        -partialU (exteriorRectangle a b W) r p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (exteriorRectangle a b W))^[m] r) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (exteriorRectangle a b W))^[i] r) p -
            ((partialV (exteriorRectangle a b W))^[i] r) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ Ω p ∧ Ω p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (exteriorRectangle a b W))^[j] (fun p => Real.log (Ω p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (exteriorRectangle a b W))^[j] φ) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (exteriorRectangle a b W) φ p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (exteriorRectangle a b W)
              ((partialV (exteriorRectangle a b W))^[i] φ) p -
            partialU (exteriorRectangle a b W)
              ((partialV (exteriorRectangle a b W))^[i] φ) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (exteriorRectangle a b W)
              ((partialV (exteriorRectangle a b W))^[i] r) p -
            partialU (exteriorRectangle a b W)
              ((partialV (exteriorRectangle a b W))^[i] r) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1))))
    (hP52PTop : IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ ∧
      ∀ p ∈ exteriorRectangle a b W,
        |((partialV (exteriorRectangle a b W))^[3] φ) p| ≤ CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV (exteriorRectangle a b W))^[3] (fun p => Real.log (Ω p))) p| ≤
          CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV (exteriorRectangle a b W))^[4] r) p| ≤ CT * |p.1| ^ (4*(q+1)+1) ∧
        |partialU (exteriorRectangle a b W)
          ((partialV (exteriorRectangle a b W))^[2] φ) p| ≤ CT * |p.1| ^ (2*(q+1)-1))
    (hP66B : ∀ u ∈ Icc a b,
      |partialU (exteriorRectangle a b W) φ (u,0)| ≤ CB * |u| ^ (-1 : ℝ) ∧
      |partialU (exteriorRectangle a b W) r (u,0) + 1/2| ≤ CB * |u| ^ (q+1) ∧
      |r (u,0) + u/2| ≤ CB * |u| ^ (q+2) ∧
      (CB * |a| ^ (q+1) ≤ 1/4 →
        |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU (exteriorRectangle a b W) r (u,0) ∧
        -partialU (exteriorRectangle a b W) r (u,0) ≤ 3/4)) :
    ∃ C > 0,
      IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ ∧
      ∀ p ∈ exteriorRectangle a b W,
        |r p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU (exteriorRectangle a b W) r p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV (exteriorRectangle a b W) r p ∧
        partialV (exteriorRectangle a b W) r p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV (exteriorRectangle a b W))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (exteriorRectangle a b W))^[j] (fun p => Real.log (Ω p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (exteriorRectangle a b W))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (exteriorRectangle a b W) φ p| ≤ C * |p.1| ^ (-1 : ℝ) := by
  let C := 2*CH + CP + CT + CB + 1
  have hC : 0 < C := by dsimp [C]; linarith
  have hHC : 2*CH ≤ C := by dsimp [C]; linarith
  have hPC : CP ≤ C := by dsimp [C]; linarith
  have hTC : CT ≤ C := by dsimp [C]; linarith
  have hBC : CP + CB ≤ C := by dsimp [C]; linarith
  have hInv : C⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hC (by positivity)).mpr hHC
  have mono {v x d : ℝ} (h : |v| ≤ d * x) (hd : d ≤ C) (hx : 0 ≤ x) :
      |v| ≤ C * x := h.trans (mul_le_mul_of_nonneg_right hd hx)
  refine ⟨C, hC, hP52PTop.1, ?_⟩
  intro p hp
  obtain ⟨hvL,hvU,hrL,hrU,huL,huU,hrDer,hrDiff,hΩL,hΩU,hω,hφ,hφu,hmφ,hmr⟩ :=
    hGeneralizedAuxBootstrap.2 p hp
  have hV : 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hp.2.1, hp.2.2.trans hW⟩
  have hrD := hrDiff 0 (by omega)
  have huD := hmr 0 (by omega)
  simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add, one_mul] at hrD huD
  have hrB := (hP66B p.1 hp.1).2.2.1
  have huB := (hP66B p.1 hp.1).2.1
  have hr : |r p + p.1/2| ≤ (CP+CB) * |p.1| ^ (q+2) := by
    have htri : |r p + p.1/2| ≤ |r p - r (p.1,0)| + |r (p.1,0) + p.1/2| := by
      calc
        _ = |(r p-r (p.1,0))+(r (p.1,0)+p.1/2)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have hd : CP * p.2 * |p.1| ^ (q+2) ≤ CP * |p.1| ^ (q+2) := by
      calc
        _ ≤ CP * 1 * |p.1| ^ (q+2) := by gcongr; exact hV.2
        _ = _ := by ring
    have he : q+1+1 = q+2 := by ring
    rw [he] at hrD
    nlinarith
  have hu : |partialU (exteriorRectangle a b W) r p + 1/2| ≤
      (CP+CB) * |p.1| ^ (q+1) := by
    have htri := abs_add_le
      (partialU (exteriorRectangle a b W) r p - partialU (exteriorRectangle a b W) r (p.1,0))
      (partialU (exteriorRectangle a b W) r (p.1,0) + 1/2)
    have hd : CP * p.2 * |p.1| ^ (q+1) ≤ CP * |p.1| ^ (q+1) := by
      calc
        _ ≤ CP * 1 * |p.1| ^ (q+1) := by gcongr; exact hV.2
        _ = _ := by ring
    have heq : partialU (exteriorRectangle a b W) r p -
        partialU (exteriorRectangle a b W) r (p.1,0) +
        (partialU (exteriorRectangle a b W) r (p.1,0) + 1/2) =
        partialU (exteriorRectangle a b W) r p + 1/2 := by ring
    rw [heq] at htri
    nlinarith
  refine ⟨mono hr hBC (by positivity), mono hu hBC (by positivity),
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hvL,
    hvU.trans (mul_le_mul_of_nonneg_right hHC (by positivity)), ?_,
    (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩL,
    hΩU.trans (mul_le_mul_of_nonneg_right hHC (by positivity)), ?_, ?_,
    mono hφu hPC (by positivity)⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      have hr0 : 0 ≤ r p := (mul_nonneg (inv_nonneg.mpr (by positivity)) (abs_nonneg p.1)).trans hrL
      simpa only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, zero_add,
        Real.rpow_one, abs_of_nonneg hr0] using
          hrU.trans (mul_le_mul_of_nonneg_right hHC (abs_nonneg p.1))
    · by_cases hi4 : i = 4
      · subst i
        exact mono (hP52PTop.2 p hp).2.2.1 hTC (by positivity)
      · exact mono (hrDer i ⟨by omega, by omega⟩) hPC (by positivity)
  · intro j hj
    have hjhi := hj.2
    by_cases hj3 : j = 3
    · subst j
      exact mono (hP52PTop.2 p hp).2.1 hTC (by positivity)
    · exact mono (hω j ⟨hj.1, by omega⟩) hPC (by positivity)
  · intro j hj
    have hjhi := hj.2
    by_cases hj3 : j = 3
    · subst j
      exact mono (hP52PTop.2 p hp).1 hTC (by positivity)
    · exact mono (hφ j ⟨hj.1, by omega⟩) hPC (by positivity)

end CriticalCollapse.P66ExtA
