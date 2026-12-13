module

public import CriticalCollapse.Proofs.C3xCont212.RectangleData
public import CriticalCollapse.Proofs.LocRi191.EdgeData

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set GtCore148 LocRi191

/--: the prescribed mixed data, represented as
(r, log Omega², phi). Off the centre/cone data set the values are immaterial. -/
noncomputable def mixedDatum (uS : ℝ) (a : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.1 = uS then XL p.2 else (0,0,a p.1)

/--: mixed centre/cone data (DM), with its supplied
corner solution on K_eta. The cone triple is (r, log Omega², phi).
The equality with the centre solution on the left triangle is recovered by
centre uniqueness, so it is not an additional analytic premise. All
derivatives are taken within the displayed closed intervals and domains. -/
structure MixedData (k : ℕ) (Λ u₁ uS X₂ η : ℝ) (a : ℝ → ℝ)
    (XL : ℝ → ℝ × ℝ × ℝ) (Ω r φ : ℝ × ℝ → ℝ) : Prop where
  order : 2 ≤ k
  u_lt : u₁ < uS
  eta_pos : 0 < η
  eta_left : u₁ ≤ uS-η
  eta_right : uS+η ≤ X₂
  centre_regular : ContDiffOn ℝ (k+1 : ℕ) a (Icc u₁ uS)
  cone_regular : ContDiffOn ℝ k XL (Icc uS X₂)
  cone_radius_regular : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (Icc uS X₂)
  cone_ray : ∀ v ∈ Icc uS X₂, edgeRay (Icc uS X₂) XL v = 0
  cone_vertex : (XL uS).1 = 0 ∧
    derivWithin (fun v => (XL v).1) (Icc uS X₂) uS = 1/2 ∧ (XL uS).2.1 = 0
  cone_positive : ∀ v ∈ Ioc uS X₂, 0 < (XL v).1
  corner_solution : IsDoubleNullSolution k Λ (Geom.kM (uS-η) uS (uS+η)) Ω r φ
  corner_positive : ∀ p ∈ Geom.kM (uS-η) uS (uS+η), p ∉ centerLine → 0 < r p
  corner_centre : ∀ t ∈ Icc (uS-η) uS, r (t,t) = 0 ∧
    partialV (Geom.kM (uS-η) uS (uS+η)) r (t,t) = 1/2 ∧
    Ω (t,t) = 1 ∧ φ (t,t) = a t
  corner_cone : ∀ v ∈ Icc uS (uS+η),
    (r (uS,v),Real.log (Ω (uS,v)),φ (uS,v)) = XL v

/-- Graph node GT-CONT-C, step 3: the corner
trace and the prescribed cone data give genuine positive-radius DR data
on the off-centre rectangle. No trace regularity or Ray premise is added. -/
theorem gtContC_stripData {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ) :
    C3xCont212.RectangleData k (uS-η/2) uS (uS+η/2) X₂
      (fun u => (r (u,uS+η/2),Real.log (Ω (u,uS+η/2)),φ (u,uS+η/2))) XL := by
  let Q := Icc (uS-η/2) uS ×ˢ Icc (uS+η/2) (uS+η)
  have hu : uS-η/2 < uS := by linarith [h.eta_pos]
  have hv : uS+η/2 < uS+η := by linarith [h.eta_pos]
  have hQ : Q ⊆ Geom.kM (uS-η) uS (uS+η) := by
    intro p hp
    exact ⟨by linarith [hp.1.1,h.eta_pos],hp.1.2,by linarith [hp.1.2,hp.2.1,h.eta_pos],hp.2.2⟩
  have hs := Model2.isDoubleNullSolution_mono h.corner_solution hQ
    ((uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv))
  have hs' : IsDoubleNullSolution k Λ
      (uIcc uS (uS-η/2) ×ˢ uIcc (uS+η/2) (uS+η)) Ω r φ := by
    simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hs
  obtain ⟨hB,_,hrB,_,hRayB,_⟩ := gt23_rectangle_edgeData hu.ne' hv.ne hs'
  have hsub : Icc (uS+η/2) X₂ ⊆ Icc uS X₂ :=
    Icc_subset_Icc (by linarith [h.eta_pos]) le_rfl
  have hx : uS+η/2 < X₂ := by linarith [h.eta_right,h.eta_pos]
  refine ⟨hu,hx,h.order,?_,h.cone_regular.mono hsub,?_,h.cone_radius_regular.mono hsub,?_,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_ge hu.le] using hB
  · simpa only [uIcc_of_ge hu.le] using hrB
  · simpa only [uIcc_of_ge hu.le] using hRayB
  · intro v hv'
    exact (C3xCont212.gtContR0_edgeRay_restrict hsub (uniqueDiffOn_Icc hx)
      (uniqueDiffOn_Icc (by linarith [h.eta_right,h.eta_pos]))
      (h.cone_regular.of_le (by exact_mod_cast h.order)) hv').trans (h.cone_ray v (hsub hv'))
  · exact h.corner_cone _ ⟨by linarith [h.eta_pos],by linarith [h.eta_pos]⟩
  · intro u hu'
    apply h.corner_positive (u,uS+η/2)
      ⟨by linarith [hu'.1,h.eta_pos],hu'.2,by linarith [hu'.2,h.eta_pos],by linarith [h.eta_pos]⟩
    change u ≠ uS+η/2
    linarith [hu'.2,h.eta_pos]
  · intro v hv'
    exact h.cone_positive v ⟨by linarith [hv'.1,h.eta_pos],hv'.2⟩

end CriticalCollapse.Gcc258
