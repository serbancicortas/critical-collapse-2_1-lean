module

public import CriticalCollapse.Proofs.P66ExtB.ApplicationContract

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP, final size projection (P66-BOOTSTRAP section 4):
pointwise and TOP rows give all printed size rows, including the radius
and ingoing-radius asymptotics. Only elementary source-row projections
are taken here; the root supplies them from landed bootstrap theorems. -/
theorem applicationSize_from_rows {q C CB CP CT Λ a b lo W : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hW1 : W ≤ 1)
    (hCP : 0 < CP)
    {Ω r φ Ωout rout φout : ℝ × ℝ → ℝ}
    (hBelow : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ω r φ)
    (hB : ∀ u ∈ Icc a b,
      let D := Icc a b ×ˢ Icc lo 0
      |partialU D φ (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4)
    (hBValues : ∀ u ∈ Icc a b,
      Ωout (u,0) = Ω (u,0) ∧ rout (u,0) = r (u,0) ∧ φout (u,0) = φ (u,0)) :
    let CH := max (max C CB) 4
    let K := Icc a b ×ˢ Icc 0 W
    ∀ (_hPoint : ∀ p ∈ K,
      (2*CH)⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*CH*|p.1|^(q+2) ∧
      (2*CH)⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*CH*|p.1| ∧
      (2*CH)⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*CH ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
      (2*CH)⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*CH*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CP*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1, |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
      (∀ i ≤ 1, |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))),
    ∀ (_hTop : IsDoubleNullSolution 3 Λ K Ωout rout φout ∧ ∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT*|p.1|^(2*(q+1)-1)),
    let CS := max (max (max (2*CH) CP) CT) (CB+CP)
    IsDoubleNullSolution 3 Λ K Ωout rout φout ∧
    (∀ p ∈ K,
      (2*(max (max C CB) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max C CB) 4)*|p.1|^(q+2) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max C CB) 4)*|p.1| ∧
      (2*(max (max C CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max C CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max C CB) 4)*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤
        CP*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CP*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i : ℝ)+1)*(q+1)-1)) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i : ℝ)+1)*(q+1)))) ∧
    (∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT*|p.1|^(2*(q+1)-1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP)*|p.1|^(q+1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ CS*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ CS*|p.1|^(q+1) ∧
      CS⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧ partialV K rout p ≤ CS*|p.1|^(q+2) ∧
      (∀ i ≤ 4, |((partialV K)^[i] rout) p| ≤ CS*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      CS⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ CS*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ CS*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] φout) p| ≤ CS*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CS*|p.1|^(-1 : ℝ)) := by
  intro CH K hPoint hTop CS
  let N := Icc a b ×ˢ Icc lo (0 : ℝ)
  have hCH : 0 < CH := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  have h2CH : 0 < 2*CH := by positivity
  have hCPCS : CP ≤ CS := (le_max_right (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hCTCS : CT ≤ CS := (le_max_right _ _).trans (le_max_left _ _)
  have h2CHCS : 2*CH ≤ CS := (le_max_left (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hBCS : CB+CP ≤ CS := le_max_right _ _
  have hCS : 0 < CS := hCP.trans_le hCPCS
  have hInv : CS⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hCS h2CH).mpr h2CHCS
  have hTangential : ∀ u ∈ Icc a b,
      partialU K rout (u,0) = partialU N r (u,0) := by
    intro u hu
    have hNeg := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
      (hBelow.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩)
    have hOut := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.le⟩)
      (hTop.1.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,le_rfl,hW.le⟩)
    have hOut' : HasDerivWithinAt (fun t => r (t,0)) (partialU K rout (u,0)) (Icc a b) u :=
      hOut.congr_of_mem (fun t ht => (hBValues t ht).2.1.symm) hu
    exact (hOut'.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
      (hNeg.derivWithin (uniqueDiffOn_Icc hab u hu))
  have hAsym : ∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP)*|p.1|^(q+1) := by
    intro p hp
    have hw : p.2 ≤ 1 := hp.2.2.trans hW1
    obtain ⟨_,hRad,hRu,_⟩ := hB p.1 hp.1
    obtain ⟨_,_,_,_,_,_,_,hDiffR,_,_,_,_,_,_,hDiffU⟩ := hPoint p hp
    have hDiffR := hDiffR 0 (by omega)
    have hDiffU := hDiffU 0 (by omega)
    simp only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_add,one_mul] at hDiffR hDiffU
    have hDiffR' : |rout p-rout (p.1,0)| ≤ CP*|p.1|^(q+2) := by
      calc
        _ ≤ CP*p.2*|p.1|^((q+1)+1) := hDiffR
        _ ≤ CP*1*|p.1|^((q+1)+1) := by gcongr
        _ = CP*|p.1|^(q+2) := by congr 2 <;> ring
    have hDiffU' : |partialU K rout p-partialU K rout (p.1,0)| ≤ CP*|p.1|^(q+1) :=
      hDiffU.trans (mul_le_mul_of_nonneg_right
        (by nlinarith : CP*p.2 ≤ CP) (by positivity))
    have hRad' : |rout (p.1,0)+p.1/2| ≤ CB*|p.1|^(q+2) := by
      rw [(hBValues p.1 hp.1).2.1]
      exact hRad
    have hRu' : |partialU K rout (p.1,0)+1/2| ≤ CB*|p.1|^(q+1) := by
      rw [hTangential p.1 hp.1]
      exact hRu
    constructor
    · calc
        _ = |(rout p-rout (p.1,0))+(rout (p.1,0)+p.1/2)| := by congr 1; ring
        _ ≤ |rout p-rout (p.1,0)|+|rout (p.1,0)+p.1/2| := abs_add_le _ _
        _ ≤ CP*|p.1|^(q+2)+CB*|p.1|^(q+2) := add_le_add hDiffR' hRad'
        _ = _ := by ring
    · calc
        _ = |(partialU K rout p-partialU K rout (p.1,0))+(partialU K rout (p.1,0)+1/2)| := by congr 1; ring
        _ ≤ |partialU K rout p-partialU K rout (p.1,0)|+|partialU K rout (p.1,0)+1/2| := abs_add_le _ _
        _ ≤ CP*|p.1|^(q+1)+CB*|p.1|^(q+1) := add_le_add hDiffU' hRu'
        _ = _ := by ring
  refine ⟨hTop.1,hPoint,hTop.2,hAsym,?_⟩
  intro p hp
  obtain ⟨hVl,hVu,hRl,hRu,_,_,hrj,_,hΩl,hΩu,hωj,hφj,hφu,_,_⟩ := hPoint p hp
  obtain ⟨hφ3,hω3,hr4,_⟩ := hTop.2 p hp
  have hAs := hAsym p hp
  refine ⟨hAs.1.trans ?_,hAs.2.trans ?_,?_,hVu.trans ?_,?_,?_,hΩu.trans ?_,?_,?_,hφu.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hBCS (by positivity)
  · exact mul_le_mul_of_nonneg_right hBCS (by positivity)
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hVl
  · exact mul_le_mul_of_nonneg_right h2CHCS (by positivity)
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      have hrpos : 0 ≤ rout p := (mul_nonneg (inv_nonneg.mpr h2CH.le) (abs_nonneg _)).trans hRl
      simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_mul,zero_add,
        Real.rpow_one,abs_of_nonneg hrpos] using
        hRu.trans (mul_le_mul_of_nonneg_right h2CHCS (abs_nonneg p.1))
    · by_cases hi3 : i ≤ 3
      · exact (hrj i ⟨by omega,hi3⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
      · have hi4 : i = 4 := by omega
        subst i
        exact hr4.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩl
  · exact mul_le_mul_of_nonneg_right h2CHCS (by positivity)
  · intro j hj
    by_cases hj2 : j ≤ 2
    · exact (hωj j ⟨hj.1,hj2⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
    · have hj3 : j = 3 := by have ht := hj.2; omega
      subst j
      exact hω3.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · intro j hj
    by_cases hj2 : j ≤ 2
    · exact (hφj j ⟨hj.1,hj2⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
    · have hj3 : j = 3 := by have ht := hj.2; omega
      subst j
      exact hφ3.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · exact mul_le_mul_of_nonneg_right hCPCS (by positivity)

end CriticalCollapse.P66ExtB
