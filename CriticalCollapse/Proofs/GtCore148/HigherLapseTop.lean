module

public import CriticalCollapse.Proofs.GtCore148.HigherLapse

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull CtxHol Goursat MeasureTheory intervalIntegral

/-- Graph node GT-22#higher-order-induction:
the pure second lapse estimate holds even at the top k=2 order. It is obtained
from the actual Volterra identities on each point's closed past rectangle,
without assuming a third lapse derivative or compactness of S. -/
theorem gt22_lapseSecond_past_top {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ C P T A : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hb : FirstOrderBound D S C Ω r φ)
    (hMixed : ∀ p ∈ S, |partialU D (partialV D φ) p| ≤ P ∧ |partialV D (partialU D φ) p| ≤ P)
    (hPure : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T)
    (hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ A ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ A) :
    ∀ p ∈ S,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ A+(v₂-v₁)*(T*C+C*P+|Λ|/2*C^2) ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ A+(u₂-u₁)*(T*C+C*P+|Λ|/2*C^2) := by
  let ω := fun q => Real.log (Ω q)
  let B := T*C+C*P+|Λ|/2*C^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs := hdev.2.2.2.2.2.1
  have hs2 := gt19_solution_two hs
  have hφ2 := hs2.2.2.2.2.1
  have hω2 : ContDiffOn ℝ 2 ω D :=
    hs2.2.2.1.log (fun q hq => (hs2.2.2.2.2.2.1 q hq).ne')
  have hforce1 : ContDiffOn ℝ 1 (omegaForcing Λ D Ω φ) D :=
    ((contDiffOn_partialU (n := 1) hφ2 hs.2.1).mul (contDiffOn_partialV (n := 1) hφ2 hs.2.1)).neg.add
      (contDiffOn_const.mul (hs2.2.2.1.of_le (by norm_num)))
  have hdb := gt22_lapseSource_derivatives hs (fun _ hp => (H.subset hp).2) hC hP hT hb hMixed hPure
  intro p hp
  have hpR := (H.subset hp).1
  have hU0 : 0 ≤ u₂-u₁ := by linarith [hpR.1.1,hpR.1.2]
  have hV0 : 0 ≤ v₂-v₁ := by linarith [hpR.2.1,hpR.2.2]
  by_cases heU : p.1=u₁
  · have he := hEdge p (Or.inl ⟨heU,hpR.2⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right (mul_nonneg hV0 hB)),
      he.2.trans (le_add_of_nonneg_right (mul_nonneg hU0 hB))⟩
  by_cases heV : p.2=v₁
  · have he := hEdge p (Or.inr ⟨hpR.1,heV⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right (mul_nonneg hV0 hB)),
      he.2.trans (le_add_of_nonneg_right (mul_nonneg hU0 hB))⟩
  have hu : u₁ < p.1 := lt_of_le_of_ne hpR.1.1 (Ne.symm heU)
  have hv : v₁ < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm heV)
  let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
  have hQS : Q ⊆ S := fun q hq => H.past p hp q
    ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
  have hQD : Q ⊆ D := fun _ hq => (H.subset (hQS hq)).2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hsol := Model2.isDoubleNullSolution_mono hs2 hQD hQ
  have hrad : ∀ q ∈ Q, 0 < r q := fun q hq => hr₀.trans_le (hr q (hQS hq))
  have hforceEq : EqOn (omegaForcing Λ Q Ω φ) (omegaForcing Λ D Ω φ) Q := by
    intro q hq
    have he := gt22_restrictSecond hs.2.1 hQD hQ hφ2 hq
    unfold omegaForcing
    rw [he.1,he.2.1]
  have hforcingU : ∀ q ∈ Q, partialU Q (omegaForcing Λ Q Ω φ) q = partialU D (omegaForcing Λ D Ω φ) q := by
    intro q hq
    rw [partialU_congr hforceEq hq]
    exact Model2.partialU_subset hQD hQ hq (hforce1.differentiableOn one_ne_zero q (hQD hq))
  have hforcingV : ∀ q ∈ Q, partialV Q (omegaForcing Λ Q Ω φ) q = partialV D (omegaForcing Λ D Ω φ) q := by
    intro q hq
    rw [partialV_congr hforceEq hq]
    exact Model2.partialV_subset hQD hQ hq (hforce1.differentiableOn one_ne_zero q (hQD hq))
  have htrans := ctxHol_omega_transports hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hsol)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hrad) 1 le_rfl
  have hU : ∀ q ∈ Q, partialU D (partialU D ω) q =
      iteratedDerivWithin 2 (fun u => ω (u,v₁)) (Icc u₁ p.1) q.1+
        ∫ t in v₁..q.2, partialU D (omegaForcing Λ D Ω φ) (q.1,t) := by
    intro q hq
    have he := htrans.1 q (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hq)
    simp only [uIcc_of_le hu.le,uIcc_of_le hv.le,Function.iterate_succ_apply,Function.iterate_zero_apply] at he
    rw [(gt22_restrictSecond hs.2.1 hQD hQ hω2 hq).2.2.1] at he
    refine he.trans ?_
    congr 1
    apply integral_congr
    intro t ht
    have ht' : t ∈ Icc v₁ p.2 := by
      rw [uIcc_of_le hq.2.1] at ht
      exact ⟨ht.1,ht.2.trans hq.2.2⟩
    exact hforcingU (q.1,t) ⟨hq.1,ht'⟩
  have hV : ∀ q ∈ Q, partialV D (partialV D ω) q =
      iteratedDerivWithin 2 (fun v => ω (u₁,v)) (Icc v₁ p.2) q.2+
        ∫ t in u₁..q.1, partialV D (omegaForcing Λ D Ω φ) (t,q.2) := by
    intro q hq
    have he := htrans.2 q (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hq)
    simp only [uIcc_of_le hu.le,uIcc_of_le hv.le,Function.iterate_succ_apply,Function.iterate_zero_apply] at he
    rw [(gt22_restrictSecond hs.2.1 hQD hQ hω2 hq).2.2.2.2.2] at he
    refine he.trans ?_
    congr 1
    apply integral_congr
    intro t ht
    have ht' : t ∈ Icc u₁ p.1 := by
      rw [uIcc_of_le hq.1.1] at ht
      exact ⟨ht.1,ht.2.trans hq.1.2⟩
    exact hforcingV (t,q.2) ⟨ht',hq.2⟩
  have hpp : p ∈ Q := ⟨⟨hu.le,le_rfl⟩,hv.le,le_rfl⟩
  have hbaseU := hU (p.1,v₁) ⟨hpp.1,le_rfl,hv.le⟩
  have hbaseV := hV (u₁,p.2) ⟨⟨le_rfl,hu.le⟩,hpp.2⟩
  simp only [integral_same,add_zero] at hbaseU hbaseV
  have heU := hU p hpp
  have heV := hV p hpp
  rw [← hbaseU] at heU
  rw [← hbaseV] at heV
  have hiU := gt22_integral_abs_le hv.le
    (fun t ht => (hdb (p.1,t) (gt22_segmentV H hp t ht)).1)
  have hiV := gt22_integral_abs_le hu.le
    (fun t ht => (hdb (t,p.2) (gt22_segmentU H hp t ht)).2)
  constructor
  · rw [heU]
    exact (abs_add_le _ _).trans ((add_le_add
      (hEdge (p.1,v₁) (Or.inr ⟨hpR.1,rfl⟩)).1 hiU).trans
        (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.2.2 v₁) hB)))
  · rw [heV]
    exact (abs_add_le _ _).trans ((add_le_add
      (hEdge (u₁,p.2) (Or.inl ⟨rfl,hpR.2⟩)).2 hiV).trans
        (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.1.2 u₁) hB)))

end CriticalCollapse.GtCore148
