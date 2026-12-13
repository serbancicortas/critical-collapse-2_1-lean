module

public import CriticalCollapse.Proofs.Ria279.LapseTriangle
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology MeasureTheory DoubleNull CentreExt LocRi191

/-- Graph node RIB-LAPSE2, exact triangle transport in (2.2.1)
(RI-GAPS-B L173–179): the rectangle identity extends to the closed
triangle, including its top edge and diagonal, using only C1 L and Q. -/
theorem ribLapse2_triangle_transport_identity {D : Set (ℝ × ℝ)}
    {L Q : ℝ × ℝ → ℝ} {u w : ℝ} (huw : u < w)
    (hD : UniqueDiffOn ℝ D) (hL : ContDiffOn ℝ 1 L D) (hQ : ContDiffOn ℝ 1 Q D)
    (hsub : centreTriangle u w ⊆ D) (he : EqOn (partialU D L) Q D) :
    ∀ v ∈ Icc u w, partialV D L (v,v)-partialV D L (u,v) =
      ∫ s in u..v, partialV D Q (s,v) := by
  let T := centreTriangle u w
  have hT : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hc := (contDiffOn_partialV (n := 0) hL hD).continuousOn
  have hq := ((contDiffOn_partialV (n := 0) hQ hD).continuousOn).mono hsub
  let f : C(T,ℝ) := ⟨fun q => partialV D Q q.1,continuousOn_iff_continuous_domRestrict.mp hq⟩
  obtain ⟨g,hg⟩ := f.exists_restrict_eq hT
  have hgq (q : ℝ × ℝ) (hqT : q ∈ T) : g q = partialV D Q q :=
    congrArg (fun k : C(T,ℝ) => k ⟨q,hqT⟩) hg
  have hint : Continuous (fun q : ℝ × ℝ => ∫ s in u..q.1, g (s,q.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_fst
  have inner (t : ℝ) (ht : t ∈ Ico u w) :
      partialV D L (t,t)-partialV D L (u,t) = ∫ s in u..t, g (s,t) := by
    by_cases hut : u = t
    · simp only [← hut,sub_self,intervalIntegral.integral_same]
    have hut' : u < t := lt_of_le_of_ne ht.1 hut
    have hslice (b : ℝ) (hb : b ∈ Icc u t) : (b,t) ∈ D := hsub ⟨hb.1,hb.2,ht.2.le⟩
    have hrectId (b : ℝ) (hb : b ∈ Ico u t) :
        partialV D L (b,t)-partialV D L (u,t) = ∫ s in u..b, g (s,t) := by
      have hrect : Icc u b ×ˢ Icc ((b+t)/2) ((t+w)/2) ⊆ D := by
        intro q hqR
        apply hsub
        exact ⟨hqR.1.1,by linarith only [hqR.1.2,hqR.2.1,hb.2],
          by linarith only [hqR.2.2,ht.2]⟩
      rw [ribLapse2_rectangle_transport hb.1
        (show (b+t)/2 < t by linarith only [hb.2])
        (show t < (t+w)/2 by linarith only [ht.2]) hD hL hQ hrect he]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hb.1] at hs
      exact (hgq (s,t) ⟨hs.1,hs.2.trans hb.2.le,ht.2.le⟩).symm
    have hcl : closure (Ico u t) = Icc u t := closure_Ico hut'.ne
    have hc1 : ContinuousOn (fun b => partialV D L (b,t)-partialV D L (u,t)) (Icc u t) :=
      (hc.comp (by fun_prop) hslice).sub continuousOn_const
    have hc2 : ContinuousOn (fun b => ∫ s in u..b, g (s,t)) (Icc u t) :=
      (hint.comp (by fun_prop : Continuous (fun b : ℝ => (b,t)))).continuousOn
    exact Set.EqOn.of_subset_closure hrectId hc1 hc2 Ico_subset_Icc_self
      (by rw [hcl]) ⟨hut'.le,le_rfl⟩
  have hslice (v : ℝ) (hv : v ∈ Icc u w) : (u,v) ∈ D := hsub ⟨le_rfl,hv.1,hv.2⟩
  have hdiag (v : ℝ) (hv : v ∈ Icc u w) : (v,v) ∈ D := hsub ⟨hv.1,le_rfl,hv.2⟩
  have hc1 : ContinuousOn (fun v => partialV D L (v,v)-partialV D L (u,v)) (Icc u w) :=
    (hc.comp (by fun_prop) hdiag).sub (hc.comp (by fun_prop) hslice)
  have hc2 : ContinuousOn (fun v => ∫ s in u..v, g (s,v)) (Icc u w) :=
    (hint.comp (by fun_prop : Continuous (fun v : ℝ => (v,v)))).continuousOn
  have hcl : closure (Ico u w) = Icc u w := closure_Ico huw.ne
  intro v hv
  have hfinal := Set.EqOn.of_subset_closure inner hc1 hc2 Ico_subset_Icc_self (by rw [hcl]) hv
  dsimp only at hfinal
  rw [hfinal]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hv.1] at hs
  exact hgq (s,v) ⟨hs.1,hs.2,hv.2⟩

end CriticalCollapse.Ria279
