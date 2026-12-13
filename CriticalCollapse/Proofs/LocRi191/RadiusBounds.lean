module

public import CriticalCollapse.Proofs.LocRi191.Radius
public import CriticalCollapse.Proofs.LocRi191.Triangle

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1131):
the wave equation gives the two radius derivative signs and monotonicity on
every compact centre triangle, and hence r >= (v-u)/2. -/
theorem improveA3_radius_monotonicity {D : Set (ℝ × ℝ)} {Λ u v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huv : u < v) (hsub : centreTriangle u v ⊆ D)
    (hr : ∀ p ∈ centreTriangle u v, 0 ≤ r p)
    (hc : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2)) :
    (∀ p ∈ centreTriangle u v, 1/2 ≤ partialV D r p ∧ partialU D r p ≤ -(1/2)) ∧
    (∀ p ∈ centreTriangle u v, r p ≤ r (u,v)) ∧ (v-u)/2 ≤ r (u,v) := by
  let T := centreTriangle u v
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hcl : ∀ p ∈ T, p ∈ closure (interior D) := fun p hp =>
    closure_mono (interior_mono hsub) (mem_closure_interior_centreTriangle huv hp)
  have hder : ∀ p ∈ T, 1/2 ≤ partialV D r p ∧ partialU D r p ≤ -(1/2) := by
    intro p hp
    have hU : ∀ t ∈ Icc p.1 p.2, (t,p.2) ∈ T :=
      fun t ht => ⟨hp.1.trans ht.1,ht.2,hp.2.2⟩
    have hV : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ T :=
      fun t ht => ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩
    refine ⟨improveA3_partialV_lower hs hΛ hp.2.1 (fun t ht => hsub (hU t ht))
      (fun t ht => hr _ (hU t ht)) (hc p.2 ⟨hp.1.trans hp.2.1,hp.2.2⟩).2.1,?_⟩
    have hi := improveA3_partialU_identity (u := p.1) (v := p.2) hs
      (by simpa only [uIcc_of_le hp.2.1] using (fun t ht => hsub (hV t ht)))
      (by simpa only [uIcc_of_le hp.2.1] using (fun t ht => hcl _ (hV t ht)))
      (hc p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩).2.2
    have hn : 0 ≤ ∫ t in p.1..p.2, Ω (p.1,t)*r (p.1,t) :=
      intervalIntegral.integral_nonneg hp.2.1 (fun t ht =>
        mul_nonneg (hs.2.2.2.2.2.1 _ (hsub (hV t ht))).le (hr _ (hV t ht)))
    have hm := mul_nonpos_of_nonpos_of_nonneg (show Λ/2 ≤ 0 by linarith) hn
    linarith
  have hle : ∀ p ∈ T, r p ≤ r (u,v) := by
    intro p hp
    have hsegU : ∀ t ∈ Icc u p.1, (t,p.2) ∈ T :=
      fun t ht => ⟨ht.1,ht.2.trans hp.2.1,hp.2.2⟩
    have hsegV : ∀ t ∈ Icc p.2 v, (u,t) ∈ T :=
      fun t ht => ⟨le_rfl,(hp.1.trans hp.2.1).trans ht.1,ht.2⟩
    have hiU := Energy2.integral_partialU_segment (a := u) (b := p.1) (V := p.2) hs.2.1 hr1
      (by simpa only [uIcc_of_le hp.1] using (fun t ht => hsub (hsegU t ht)))
    have hiV := Energy2.integral_partialV_segment (a := p.2) (b := v) (u := u) hs.2.1 hr1
      (by simpa only [uIcc_of_le hp.2.2] using (fun t ht => hsub (hsegV t ht)))
    have hnU : 0 ≤ ∫ t in u..p.1, -partialU D r (t,p.2) :=
      intervalIntegral.integral_nonneg hp.1 (fun t ht => by
        have hh := (hder _ (hsegU t ht)).2
        linarith)
    have hnV : 0 ≤ ∫ t in p.2..v, partialV D r (u,t) :=
      intervalIntegral.integral_nonneg hp.2.2 (fun t ht => by
        have hh := (hder _ (hsegV t ht)).1
        linarith)
    rw [intervalIntegral.integral_neg,hiU] at hnU
    rw [hiV] at hnV
    linarith
  refine ⟨hder,hle,?_⟩
  have hseg : ∀ t ∈ Icc u v, (u,t) ∈ T := fun t ht => ⟨le_rfl,ht⟩
  have hi := Energy2.integral_partialV_segment (a := u) (b := v) (u := u) hs.2.1 hr1
    (by simpa only [uIcc_of_le huv.le] using (fun t ht => hsub (hseg t ht)))
  have hvc := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hint : IntervalIntegrable (fun t => partialV D r (u,t)) volume u v :=
    (hvc.comp (by fun_prop) (fun t ht => hsub (hseg t ht))).intervalIntegrable_of_Icc huv.le
  have hh := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hint
    (fun t ht => (hder _ (hseg t ht)).1)
  rw [intervalIntegral.integral_const,hi,(hc u ⟨le_rfl,huv.le⟩).1,sub_zero] at hh
  simp only [smul_eq_mul] at hh
  linarith

end CriticalCollapse.LocRi191
