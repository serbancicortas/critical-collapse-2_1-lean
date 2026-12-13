module

public import CriticalCollapse.Proofs.Cxt273.StageOne
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt BdBondi

/-- Graph node GT-CT-CEXT#stage2: relative
openness supplies the actual far rectangle past v=a and the extended
restart cone. The positive radius slope persists there with half the
old lower bound. These geometric inputs follow from the source PERS
hypotheses, without an extra openness or positivity assumption. -/
theorem gtCtCext_stage2_geometry {Λ R a eta K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ)
    (haR : a < 2*R) (heta : eta ∈ Ioo 0 a) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ a+eps0 < 2*R ∧
      (Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0)) ⊆ D ∧
      (∀ v ∈ Icc (a-eta) (a+eps0), (a-eta,v) ∈ D ∧
        K⁻¹/2 < partialV D r (a-eta,v)) := by
  have ha : 0 < a := heta.1.trans heta.2
  have hz : ((0,0) : ℝ × ℝ) ∈ centreTriangle 0 a \ {(a,a)} := by
    refine ⟨⟨le_rfl,le_rfl,ha.le⟩,?_⟩
    intro he
    have he' := congrArg Prod.fst he
    dsimp at he'
    linarith
  have hK : 0 < K :=
    (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ (hfill hz)).trans_le (hb.lapseUpper _ hz)
  have hki : 0 < K⁻¹ := inv_pos.mpr hK
  have hv : ContinuousOn (partialV D r) D :=
    (Calc.contDiffOn_partialV (n := 2) hdev.2.2.2.2.2.1.2.1 hdev.2.2.2.2.2.1.2.2.2.1).continuousOn
  obtain ⟨U,hU,hDU⟩ := hdev.2.2.1
  obtain ⟨V,hV,hDV⟩ := continuousOn_iff'.mp hv (Ioi (K⁻¹/2)) isOpen_Ioi
  let S : Set (ℝ × ℝ) := Icc 0 (a-eta) ×ˢ {a}
  have hS : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hSW : S ⊆ U ∩ V := by
    intro p hp
    have hp2 : p.2 = a := hp.2
    have hpold : p ∈ centreTriangle 0 a \ {(a,a)} := by
      refine ⟨⟨hp.1.1,?_,hp2.le⟩,?_⟩
      · linarith [hp.1.2,heta.1]
      · intro he
        have he' := congrArg Prod.fst he
        dsimp at he'
        linarith [hp.1.2,heta.1]
    have hpD := hfill hpold
    have hpU : p ∈ U := by rw [hDU] at hpD; exact hpD.1
    have hpP : p ∈ (partialV D r) ⁻¹' Ioi (K⁻¹/2) ∩ D :=
      ⟨by change K⁻¹/2 < partialV D r p; linarith [hb.radiusVLower p hpold],hpD⟩
    rw [hDV] at hpP
    exact ⟨hpU,hpP.1⟩
  obtain ⟨δ,hδ,hδW⟩ := hS.exists_cthickening_subset_open (hU.inter hV) hSW
  let eps0 := min δ (2*R-a) / 2
  have heps : 0 < eps0 := by dsimp [eps0]; positivity
  have hepsδ : eps0 ≤ δ := by dsimp [eps0]; linarith [min_le_left δ (2*R-a)]
  have hepsR : a+eps0 < 2*R := by dsimp [eps0]; linarith [min_le_right δ (2*R-a)]
  have hfar : ∀ p ∈ Icc 0 (a-eta) ×ˢ Icc (a-eta/2) (a+eps0),
      p ∈ D ∧ K⁻¹/2 < partialV D r p := by
    intro p hp
    by_cases hpv : p.2 ≤ a
    · have hpold : p ∈ centreTriangle 0 a \ {(a,a)} := by
        refine ⟨⟨hp.1.1,?_,hpv⟩,?_⟩
        · linarith [hp.1.2,hp.2.1,heta.1]
        · intro he
          have he' := congrArg Prod.fst he
          dsimp at he'
          linarith [hp.1.2,heta.1]
      exact ⟨hfill hpold,by linarith [hb.radiusVLower p hpold]⟩
    · have hdist : dist p (p.1,a) ≤ δ := by
        rw [Prod.dist_eq]
        simp only [Real.dist_eq,sub_self,abs_zero]
        rw [abs_of_nonneg (by linarith : 0 ≤ p.2-a)]
        exact max_le hδ.le (by linarith [hp.2.2])
      have hpW := hδW (Metric.mem_cthickening_of_dist_le p (p.1,a) δ S
        ⟨hp.1,rfl⟩ hdist)
      have hpT : p ∈ domainOfDependence R :=
        ⟨hp.1.1,by linarith [hp.1.2,hp.2.1,heta.1],hp.2.2.trans hepsR.le⟩
      have hpD : p ∈ D := by rw [hDU]; exact ⟨hpW.1,hpT⟩
      have hpP : p ∈ V ∩ D := ⟨hpW.2,hpD⟩
      rw [← hDV] at hpP
      exact ⟨hpD,hpP.1⟩
  refine ⟨eps0,heps,hepsR,(fun p hp => (hfar p hp).1),?_⟩
  intro v hv'
  by_cases hv0 : v ≤ a
  · have hpold : (a-eta,v) ∈ centreTriangle 0 a \ {(a,a)} := by
      refine ⟨⟨by linarith [heta.2],hv'.1,hv0⟩,?_⟩
      intro he
      have he' := congrArg Prod.fst he
      dsimp at he'
      linarith [heta.1]
    exact ⟨hfill hpold,by linarith [hb.radiusVLower _ hpold]⟩
  · exact hfar (a-eta,v) ⟨⟨by linarith [heta.2],le_rfl⟩,⟨by linarith [heta.1],hv'.2⟩⟩

end CriticalCollapse.Upg277
