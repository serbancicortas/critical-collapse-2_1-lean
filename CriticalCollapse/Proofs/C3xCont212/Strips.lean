module

public import CriticalCollapse.Proofs.C3xCont212.RectangleData

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set GtCore148 Gt10Fix169 Goursat LocRi191

/-- Graph node GT-CONT-R0: from bare DR data,
construct the two genuine, positive-width full-system strips along L and B.
The common positive radius gap is derived from compactness of the data. -/
theorem gtContR0_strips {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ} (h : RectangleData k u₁ u₂ ξ₁ ξ₂ XB XL) :
    ∃ uL ∈ Icc u₁ u₂, ∃ ξB ∈ Icc ξ₁ ξ₂, uL < u₂ ∧ ξ₁ < ξB ∧
      ∃ (r₀ : ℝ) (YL YB : ℝ × ℝ → ℝ × ℝ × ℝ), 0 < r₀ ∧
        IsDoubleNullSolution k Λ (Icc uL u₂ ×ˢ Icc ξ₁ ξ₂)
          (fun p => Real.exp (YL p).2.1) (fun p => (YL p).1) (fun p => (YL p).2.2) ∧
        IsDoubleNullSolution k Λ (Icc u₁ u₂ ×ˢ Icc ξ₁ ξB)
          (fun p => Real.exp (YB p).2.1) (fun p => (YB p).1) (fun p => (YB p).2.2) ∧
        (∀ p ∈ Icc uL u₂ ×ˢ Icc ξ₁ ξ₂, r₀ ≤ (YL p).1) ∧
        (∀ p ∈ Icc u₁ u₂ ×ˢ Icc ξ₁ ξB, r₀ ≤ (YB p).1) ∧
        (∀ v ∈ Icc ξ₁ ξ₂, YL (u₂,v) = XL v) ∧
        (∀ u ∈ Icc uL u₂, YL (u,ξ₁) = XB u) ∧
        (∀ v ∈ Icc ξ₁ ξB, YB (u₂,v) = XL v) ∧
        (∀ u ∈ Icc u₁ u₂, YB (u,ξ₁) = XB u) := by
  obtain ⟨r₀,hr₀,hrB,hrL⟩ := gtContR0_data_gap h
  have hB : ContDiffOn ℝ k XB (uIcc u₂ u₁) := by
    simpa only [uIcc_of_ge h.u_lt.le] using h.bottom
  have hL : ContDiffOn ℝ k XL (uIcc ξ₁ ξ₂) := by
    simpa only [uIcc_of_le h.xi_lt.le] using h.left
  have hrB' : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₂ u₁) := by
    simpa only [uIcc_of_ge h.u_lt.le] using h.radius_bottom
  have hrL' : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc ξ₁ ξ₂) := by
    simpa only [uIcc_of_le h.xi_lt.le] using h.radius_left
  have hRayB : ∀ u ∈ uIcc u₂ u₁, edgeRay (uIcc u₂ u₁) XB u = 0 := by
    simpa only [uIcc_of_ge h.u_lt.le] using h.ray_bottom
  have hRayL : ∀ v ∈ uIcc ξ₁ ξ₂, edgeRay (uIcc ξ₁ ξ₂) XL v = 0 := by
    simpa only [uIcc_of_le h.xi_lt.le] using h.ray_left
  obtain ⟨uL,huL,hune,YL,hYL,hposL,hLL,hLB⟩ :=
    gtContR0_orientedStrip h.u_lt.ne' h.xi_lt.ne h.order hr₀ hB hL hrB' hrL'
      hRayB hRayL h.corner (by simpa only [uIcc_of_le h.xi_lt.le] using hrL)
  have huL' : uL ∈ Icc u₁ u₂ := by simpa only [uIcc_of_ge h.u_lt.le] using huL
  have hu : uL < u₂ := lt_of_le_of_ne huL'.2 hune
  obtain ⟨ξB,hξB,hξne,Z,hZ,hposZ,hZL,hZB⟩ :=
    gtContR0_orientedStrip h.xi_lt.ne h.u_lt.ne' h.order hr₀ hL hB hrL' hrB'
      hRayL hRayB h.corner.symm (by simpa only [uIcc_of_ge h.u_lt.le] using hrB)
  have hξB' : ξB ∈ Icc ξ₁ ξ₂ := by simpa only [uIcc_of_le h.xi_lt.le] using hξB
  have hv : ξ₁ < ξB := lt_of_le_of_ne hξB'.1 hξne.symm
  let YB := fun p : ℝ × ℝ => Z p.swap
  have hYB := gt10_swap_solution hξne.symm h.u_lt.ne' hZ
  refine ⟨uL,huL',ξB,hξB',hu,hv,r₀,YL,YB,hr₀,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le h.xi_lt.le] using hYL
  · simpa only [uIcc_of_ge h.u_lt.le,uIcc_of_le hv.le] using hYB
  · simpa only [uIcc_of_ge hu.le,uIcc_of_le h.xi_lt.le] using hposL
  · intro p hp
    exact hposZ p.swap (by
      simpa only [mem_prod,Prod.fst_swap,Prod.snd_swap,uIcc_of_le hv.le,uIcc_of_ge h.u_lt.le] using And.intro hp.2 hp.1)
  · simpa only [uIcc_of_le h.xi_lt.le] using hLL
  · simpa only [uIcc_of_ge hu.le] using hLB
  · simpa only [YB,Prod.swap_prod_mk,uIcc_of_le hv.le] using hZB
  · simpa only [YB,Prod.swap_prod_mk,uIcc_of_ge h.u_lt.le] using hZL

end CriticalCollapse.C3xCont212
