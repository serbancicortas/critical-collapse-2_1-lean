module

public import CriticalCollapse.Proofs.Defs146.Axc2bCutoff
public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.761,L.806): closed C3
radius regularity gives one bound K on the variation of both slopes on all
smaller quadrants. K is selected on the fixed original quadrant, before eta.
The common positive corner slope is part of the stated regular-centre setup. -/
theorem gtCtAxc2b_slope_bound {uEdge H a : ℝ} (hH : 0 < H) (_ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → η ≤ H →
      ∀ p ∈ bncQuadrant uEdge η,
        |-partialU (bncQuadrant uEdge η) r p-a| ≤ K*η ∧
        |partialV (bncQuadrant uEdge η) r p-a| ≤ K*η := by
  have hD := (bnc0904_closed_calculus uEdge hH).1
  have hc := (bnc0904_closed_calculus uEdge hH).2
  have hru := Calc.contDiffOn_partialU hD hr
  have hrv := Calc.contDiffOn_partialV hD hr
  have hdu := hru.differentiableOn (by norm_num)
  have hdv := hrv.differentiableOn (by norm_num)
  obtain ⟨Ku,hKu⟩ := hc.exists_bound_of_continuousOn
    (hru.continuousOn_fderivWithin hD (by norm_num))
  obtain ⟨Kv,hKv⟩ := hc.exists_bound_of_continuousOn
    (hrv.continuousOn_fderivWithin hD (by norm_num))
  let K := max 0 (max Ku Kv)
  have hK : 0 ≤ K := le_max_left _ _
  have hKuK : Ku ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKvK : Kv ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro η hη hηH p hp
  have hsub : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hS := (bnc0904_closed_calculus uEdge hη).1
  have eU := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (1,0) hp
  have eV := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (0,1) hp
  change partialU (bncQuadrant uEdge η) r p = partialU (bncQuadrant uEdge H) r p at eU
  change partialV (bncQuadrant uEdge η) r p = partialV (bncQuadrant uEdge H) r p at eV
  have hcorner : (uEdge,uEdge) ∈ bncQuadrant uEdge H :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hconv : Convex ℝ (bncQuadrant uEdge H) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hu := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdu
    (fun q hq => (hKu q hq).trans hKuK) hcorner (hsub hp)
  have hv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdv
    (fun q hq => (hKv q hq).trans hKvK) hcorner (hsub hp)
  have hdist : ‖p-(uEdge,uEdge)‖ ≤ η := by
    rw [Prod.norm_def]
    change max ‖p.1-uEdge‖ ‖p.2-uEdge‖ ≤ η
    rw [max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]
  rw [hU,Real.norm_eq_abs] at hu
  rw [hV,Real.norm_eq_abs] at hv
  have hmul := mul_le_mul_of_nonneg_left hdist hK
  rw [eU,eV]
  constructor
  · have he : -partialU (bncQuadrant uEdge H) r p-a =
        -(partialU (bncQuadrant uEdge H) r p- -a) := by ring
    rw [he,abs_neg]
    exact hu.trans hmul
  · exact hv.trans hmul

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.761,L.806):
from the source C3 radius and positive common corner slope, choose K and a
single positive eta2 before any smaller eta; both slope bounds then hold in
the relative oscillation form needed for the proved contraction estimate. -/
theorem gtCtAxc2b_local_geometry {uEdge H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge) = 0)
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
      ∀ η : ℝ, 0 < η → η ≤ δ →
        CornerGeometry uEdge η r (a*(1-K*η/a)) (a*(1+K*η/a)) ∧
        K*η/a ≤ 1/104 ∧ Ready141.gtCtAxc2bFlatFactor*(1+52*(K*η/a)) < 1/2 := by
  obtain ⟨K,hK,hbounds⟩ := gtCtAxc2b_slope_bound hH ha hr hU hV
  let δ := min H (axc2bEta2 a K)
  have hδ : 0 < δ := lt_min hH (div_pos ha (by positivity))
  refine ⟨K,hK,δ,hδ,min_le_left _ _,?_⟩
  intro η hη hηδ
  have hηH : η ≤ H := hηδ.trans (min_le_left _ _)
  have hη2 : η ≤ axc2bEta2 a K := hηδ.trans (min_le_right _ _)
  obtain ⟨_,hθ0,hθ,hsmall⟩ := gtCtAxc2b_cutoff ha hK hη.le hη2
  have hsub : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hm : 0 < a*(1-K*η/a) := mul_pos ha (by linarith)
  refine ⟨⟨hr.mono hsub,hr0,hm,?_⟩,hθ,hsmall⟩
  intro p hp
  obtain ⟨hu,hv⟩ := hbounds η hη hηH p hp
  have hlo : a*(1-K*η/a)=a-K*η := by field_simp
  have hhi : a*(1+K*η/a)=a+K*η := by field_simp
  rw [hlo,hhi]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end CriticalCollapse.Defs146
