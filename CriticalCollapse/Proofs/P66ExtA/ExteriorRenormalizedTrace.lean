module

public import CriticalCollapse.Proofs.P66ExtA.Corner
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.BpTheta2.P52PEN

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set

set_option autoImplicit false

/-- Proposition 6.6, TeX L.2795–2802. In a source-chart development
covering the negative strip and the positive outgoing edge, the frozen
scalar jets on the seam agree with their restriction from below.
The attained outgoing datum already determines all the corner jets.
The renormalized outgoing estimates use only this geometry, classical
regularity, and the quantitative outgoing datum. -/
theorem exteriorRenormalizedTrace_on_attained_development
    {a b lo W Λ C q : ℝ} (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hC : 0 ≤ C)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hStrip : Icc a b ×ˢ Icc lo 0 ⊆ D)
    (hEdge : MapsTo (fun w => (b,w)) (Icc 0 W) D)
    (hAttain : EqOn (fun w => φ (b,w)) datum (Icc 0 W))
    (hThird : ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin 3 datum (Icc 0 W) w| ≤ C*|b|^(3*(q+1))) :
    let S := Icc a b ×ˢ Icc lo 0
    let ψ := fun u w => exteriorPsi (fun z => φ (u,z))
      (fun j => ((partialV D)^[j] φ) (u,0)) w
    (∀ u ∈ Icc a b, ∀ j ≤ 3,
      ((partialV D)^[j] φ) (u,0) = ((partialV S)^[j] φ) (u,0)) ∧
    (∀ u ∈ Icc a b, ∀ w,
      ψ u w = φ (u,w) - ∑ j ∈ Finset.range 3, w^j/(j.factorial : ℝ)*
        ((partialV S)^[j] φ) (u,0)) ∧
    (∀ j ≤ 3, ((partialV S)^[j] φ) (b,0) = iteratedDerivWithin j datum (Icc 0 W) 0) ∧
    ∀ w ∈ Icc 0 W,
      |ψ b w| ≤ C*w^3*|b|^(3*(q+1)) ∧
      |derivWithin (ψ b) (Icc 0 W) w| ≤ C*w^2*|b|^(3*(q+1)) ∧
      |iteratedDerivWithin 2 (ψ b) (Icc 0 W) w| ≤ C*w*|b|^(3*(q+1)) := by
  intro S ψ
  have hφ := hSolution.2.2.2.2.1
  have hD := hSolution.2.1
  have hLeft : UniqueDiffOn ℝ (Icc lo 0) := uniqueDiffOn_Icc hlo
  have hRight : UniqueDiffOn ℝ (Icc (0 : ℝ) W) := uniqueDiffOn_Icc hW
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hLeft
  have hMatch (u : ℝ) (hu : u ∈ Icc a b) (j : ℕ) (hj : j ≤ 3) :
      ((partialV D)^[j] φ) (u,0) = ((partialV S)^[j] φ) (u,0) := by
    have hMap : MapsTo (fun z => (u,z)) (Icc lo 0) S := fun _ hz => ⟨hu,hz⟩
    have hZero : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le,le_rfl⟩
    have hDJet := sourceSlice_partialV_jets hD hLeft (fun z hz => hStrip (hMap hz)) hφ j hj 0 hZero
    have hSJet := sourceSlice_partialV_jets hS hLeft hMap (hφ.mono hStrip) j hj 0 hZero
    exact hDJet.symm.trans hSJet
  let edge := fun w => φ (b,w)
  have hEdgeDiff : ContDiffOn ℝ 3 edge (Icc 0 W) :=
    hφ.comp (contDiffOn_const.prodMk contDiffOn_id) hEdge
  have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hCorner (j : ℕ) (hj : j ≤ 3) :
      ((partialV D)^[j] φ) (b,0) = iteratedDerivWithin j edge (Icc 0 W) 0 :=
    (sourceSlice_partialV_jets hD hRight hEdge hφ j hj 0 h0).symm
  refine ⟨hMatch,?_,?_,?_⟩
  · intro u hu w
    rw [show ψ u w = exteriorPsi (fun z => φ (u,z))
      (fun j => ((partialV D)^[j] φ) (u,0)) w from rfl, exteriorPsi_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hMatch u hu j (by have := Finset.mem_range.mp hj; omega)]
  · intro j hj
    rw [← hMatch b ⟨hab.le,le_rfl⟩ j hj, hCorner j hj]
    exact iteratedDerivWithin_congr hAttain h0
  · have hEdgeThird (w : ℝ) (hw : w ∈ Icc 0 W) :
        |iteratedDerivWithin 3 edge (Icc 0 W) w| ≤ C*|b|^(3*(q+1)) := by
      rw [iteratedDerivWithin_congr hAttain hw]
      exact hThird w hw
    have hT := exteriorPsi_taylor hW (show 0 ≤ C*|b|^(3*(q+1)) by positivity)
      hEdgeDiff hEdgeThird (fun j hj => hCorner j (by omega))
    intro w hw
    simpa only [ψ,edge,mul_assoc,mul_left_comm,mul_comm] using hT w hw


/-- Proposition 6.6, TeX L.2802 and P66-BOOTSTRAP §2.5. The two extra
outgoing fluxes for the attained scalar satisfy the landed P52P-EN
rates. The flux uses the full source-chart jets of the same solution
that supplies the seam data. -/
theorem exteriorRenormalizedFlux_on_attained_development
    {a b lo W Λ C q : ℝ} (hab : a < b) (hb : b < 0) (hlo : lo < 0)
    (hW : 0 < W) (hC : 0 ≤ C) (hq : 0 ≤ q+1)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hSolution : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hStrip : Icc a b ×ˢ Icc lo 0 ⊆ D)
    (hEdge : MapsTo (fun w => (b,w)) (Icc 0 W) D)
    (hAttain : EqOn (fun w => φ (b,w)) datum (Icc 0 W))
    (hThird : ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin 3 datum (Icc 0 W) w| ≤ C*|b|^(3*(q+1))) :
    let ψ := exteriorPsi (fun z => φ (b,z)) (fun j => ((partialV D)^[j] φ) (b,0))
    ∀ u ∈ Icc a b, |u| ≤ 1 → ∀ V ∈ Icc 0 W, V ≤ 1 → ∀ i ≤ 1,
      (∫ w in Icc 0 V, (iteratedDerivWithin (i+1) ψ (Icc 0 W) w)^2) ≤
        (C^2/3)*V^3*|u|^(2*((i : ℝ)+1)*(q+1)+2*(q+1)) := by
  intro ψ u hu hu1 V hV hV1 i hi
  let coeff := fun j => ((partialV D)^[j] φ) (b,0)
  let edge := fun w => φ (b,w)
  have hEdgeDiff : ContDiffOn ℝ 3 edge (Icc 0 W) :=
    hSolution.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hEdge
  have hψ : ContDiffOn ℝ 3 ψ (Icc 0 W) := by
    change ContDiffOn ℝ 3 (fun w => edge w-coeff 0-w*coeff 1-w^2/2*coeff 2) (Icc 0 W)
    fun_prop
  have hBounds := (exteriorRenormalizedTrace_on_attained_development hab hlo hW hC
    hSolution hStrip hEdge hAttain hThird).2.2.2
  apply P52PEN2.outgoing_flux_indexed (k := 2) hu.2 hb hu1 hV.1 hV1 hC hq (by omega)
  · exact (hψ.continuousOn_iteratedDerivWithin
      (show ((i+1 : ℕ) : WithTop ℕ∞) ≤ 3 by exact_mod_cast (show i+1 ≤ 3 by omega))
      (uniqueDiffOn_Icc hW)).mono (Icc_subset_Icc_right hV.2)
  · intro w hw
    have hwW := Icc_subset_Icc_right hV.2 hw
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa only [iteratedDerivWithin_one, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
        show ((2 : ℝ)+1)*(q+1) = 3*(q+1) by ring, mul_assoc] using (hBounds w hwW).2.1
    · simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one,
        show ((2 : ℝ)+1)*(q+1) = 3*(q+1) by ring, mul_assoc] using (hBounds w hwW).2.2

end CriticalCollapse.P66ExtA
