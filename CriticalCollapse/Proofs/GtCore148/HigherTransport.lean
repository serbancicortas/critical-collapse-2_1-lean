module

public import CriticalCollapse.Proofs.GtCore148.HigherBase
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.CtxHol.ScalarSup
public import CriticalCollapse.Proofs.GtCore148.Swap
public import CriticalCollapse.Proofs.SmallSet2.Propagation

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2 GtMisc DoubleNull CtxHol MeasureTheory intervalIntegral

/-- Graph node GT-22#higher-order-induction:
the pure second scalar transport estimate on a whole rectangle, without any
restriction on its side lengths. Its coefficient depends only on r₀ and the
lower jet bound, and is chosen before the solution and the edge second jet. -/
theorem gt22_scalarSecond_rectangle (r₀ K : ℝ) (hr₀ : 0 < r₀) :
    ∃ M ≥ 0, ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution 2 Λ Q Ω r φ →
      (∀ p ∈ Q, scalarJetU Q r φ p ∈ scalarJetBox r₀ K) →
      ∀ A ≥ 0, (∀ u ∈ Icc u₀ u₁,
        |partialU Q (partialU Q φ) (u,v₀)| ≤ A) →
      ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤
        (A+(v₁-v₀)*M)*Real.exp (M*(v₁-v₀)) := by
  obtain ⟨M,hM,hMb,-⟩ := ctxHol_scalarCoefficients_uniform r₀ K hr₀
  refine ⟨M,hM,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv Ω r φ Q hsol hj A hA hedge p hp
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hj p hp).2
  have hcoeff : ∀ p ∈ Q, |-(partialV Q r p/(2*r p))| ≤ M ∧ |phiSourceU Q r φ p| ≤ M := by
    intro p hp
    have he := hMb _ (hj p hp)
    rw [ctxHol_scalarJetU_coefficients] at he
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp he
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hφuu : ContinuousOn (partialU Q (partialU Q φ)) Q :=
    (contDiffOn_iterate_partialU hsol.2.1 2 0 (by simpa using hsol.2.2.2.2.1)).continuousOn
  have htrans : ∀ q ∈ Q, partialU Q (partialU Q φ) q =
      iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) q.1 +
        ∫ t in v₀..q.2, partialU Q (phiForcing Q r φ) (q.1,t) := by
    simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le,Function.iterate_succ_apply,
      Function.iterate_zero_apply] using (ctxHol_phi_transports hu.ne hv.ne
        (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hsol)
        (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hr) 1 le_rfl).1
  have hbase := htrans (p.1,v₀) ⟨hp.1,le_rfl,hv.le⟩
  simp only [integral_same,add_zero] at hbase
  have hcont (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g Q) :
      ContinuousOn (fun t => g (p.1,t)) (Icc v₀ v₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨hp.1,ht⟩)
  have heq : ∀ t ∈ Icc v₀ v₁,
      partialU Q (partialU Q φ) (p.1,t) = partialU Q (partialU Q φ) (p.1,v₀) +
        ∫ s in v₀..t, (-(partialV Q r (p.1,s)/(2*r (p.1,s)))*
          partialU Q (partialU Q φ) (p.1,s)+phiSourceU Q r φ (p.1,s)) := by
    intro t ht
    rw [htrans (p.1,t) ⟨hp.1,ht⟩,hbase]
    congr 1
    apply integral_congr
    intro s hs
    have hs' : s ∈ Icc v₀ v₁ := by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1,hs.2.trans ht.2⟩
    exact ctxHol_phiForcing_partialU hsol hr ⟨hp.1,hs'⟩
  have hh := ctxHol_linear_sup (hcont _ hφuu) (hcont _ hreg.1.continuousOn)
    (hcont _ hreg.2.1.continuousOn) hM hM
    (fun t ht => (hcoeff (p.1,t) ⟨hp.1,ht⟩).1)
    (fun t ht => (hcoeff (p.1,t) ⟨hp.1,ht⟩).2) (hedge p.1 hp.1) heq p.2 hp.2
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.2 _) hM))
    (by positivity))

/-- Graph node GT-22#higher-order-induction:
all first and pure/mixed second partials commute with restriction to a set
having unique within-domain derivatives. -/
theorem gt22_restrictSecond {D Q : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hsub : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q f p=partialU D f p ∧ partialV Q f p=partialV D f p ∧
    partialU Q (partialU Q f) p=partialU D (partialU D f) p ∧
    partialU Q (partialV Q f) p=partialU D (partialV D f) p ∧
    partialV Q (partialU Q f) p=partialV D (partialU D f) p ∧
    partialV Q (partialV Q f) p=partialV D (partialV D f) p := by
  have hu : EqOn (partialU Q f) (partialU D f) Q :=
    fun p hp => Model2.partialU_subset hsub hQ hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have hv : EqOn (partialV Q f) (partialV D f) Q :=
    fun p hp => Model2.partialV_subset hsub hQ hp (hf.differentiableOn (by norm_num) p (hsub hp))
  refine ⟨hu hp,hv hp,?_,?_,?_,?_⟩
  · rw [partialU_congr hu hp]
    exact Model2.partialU_subset hsub hQ hp (differentiableWithinAt_partialU hf hD (hsub hp))
  · rw [partialU_congr hv hp]
    exact Model2.partialU_subset hsub hQ hp (differentiableWithinAt_partialV hf hD (hsub hp))
  · rw [partialV_congr hu hp]
    exact Model2.partialV_subset hsub hQ hp (differentiableWithinAt_partialU hf hD (hsub hp))
  · rw [partialV_congr hv hp]
    exact Model2.partialV_subset hsub hQ hp (differentiableWithinAt_partialV hf hD (hsub hp))

/-- Graph node GT-22#higher-order-induction:
pure incoming scalar second derivatives are bounded on the original past
subset S. The Gronwall coefficient is fixed solely by r₀, |Lambda| and H₁'s
constant, before the development, rectangle and edge second-derivative bound. -/
theorem gt22_scalarSecond_past (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → RectanglePast D S u₁ u₂ v₁ v₂ →
      u₁ ≤ u₂ → v₁ ≤ v₂ → (∀ p ∈ S, r₀ ≤ r p) →
      FirstOrderBound D S C Ω r φ →
      ∀ A ≥ 0, (∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D (partialU D φ) p| ≤ A) →
      ∀ p ∈ S, |partialU D (partialU D φ) p| ≤
        (A+(v₂-v₁)*M)*Real.exp (M*(v₂-v₁)) := by
  let K := C+|Λ|/2*C^2
  obtain ⟨M,hM,hrect⟩ := gt22_scalarSecond_rectangle r₀ K hr₀
  refine ⟨M,hM,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb A hA hedge p hp
  have hboundA : A ≤ (A+(v₂-v₁)*M)*Real.exp (M*(v₂-v₁)) := by
    have hlen : 0 ≤ v₂-v₁ := sub_nonneg.mpr hv
    have hexp : 1 ≤ Real.exp (M*(v₂-v₁)) := Real.one_le_exp (by positivity)
    calc A = A*1 := by ring
         _ ≤ A*Real.exp (M*(v₂-v₁)) := mul_le_mul_of_nonneg_left hexp hA
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  have hpR := (H.subset hp).1
  by_cases heU : p.1=u₁
  · exact (hedge p (Or.inl ⟨heU,hpR.2⟩)).trans hboundA
  by_cases heV : p.2=v₁
  · exact (hedge p (Or.inr ⟨hpR.1,heV⟩)).trans hboundA
  have hu' : u₁ < p.1 := lt_of_le_of_ne hpR.1.1 (Ne.symm heU)
  have hv' : v₁ < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm heV)
  let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
  have hQS : Q ⊆ S := fun q hq => H.past p hp q
    ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
  have hQD : Q ⊆ D := fun q hq => (H.subset (hQS hq)).2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu').prod (uniqueDiffOn_Icc hv')
  have hs := hdev.2.2.2.2.2.1
  have hsol := Model2.isDoubleNullSolution_mono (GtMisc.gt19_solution_two hs) hQD hQ
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    exact_mod_cast (show 2 ≤ k+1 by have hk := hs.1; omega))
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hrad := gt22_radiusMixed_bound hdev (fun _ hq => (H.subset hq).2) hC hb
  have hK : C ≤ K := le_add_of_nonneg_right (by positivity)
  have hj : ∀ q ∈ Q, scalarJetU Q r φ q ∈ scalarJetBox r₀ K := by
    intro q hq
    have hqS := hQS hq
    have er := gt22_restrictSecond hs.2.1 hQD hQ hr2 hq
    have ef := gt22_restrictSecond hs.2.1 hQD hQ hφ2 hq
    refine ⟨?_,hr q hqS⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (hC.trans hK)]
    intro i
    fin_cases i
    · change |r q| ≤ K
      rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 q (hQD hq)).1]
      exact (hb.radius q hqS).trans hK
    · change |partialU Q r q| ≤ K
      rw [er.1]
      exact (hb.incomingRadius q hqS).trans hK
    · change |partialV Q r q| ≤ K
      rw [er.2.1]
      exact (hb.outgoingRadius q hqS).trans hK
    · change |partialU Q φ q| ≤ K
      rw [ef.1]
      exact (show |partialU D φ q| ≤ C by linarith [hb.scalarGradient q hqS,abs_nonneg (partialV D φ q)]).trans hK
    · change |partialV Q φ q| ≤ K
      rw [ef.2.1]
      exact (show |partialV D φ q| ≤ C by linarith [hb.scalarGradient q hqS,abs_nonneg (partialU D φ q)]).trans hK
    · change |partialU Q (partialU Q r) q| ≤ K
      rw [er.2.2.1]
      exact (hb.pureIncomingRadius q hqS).trans hK
    · change |partialU Q (partialV Q r) q| ≤ K
      rw [er.2.2.2.1]
      exact (hrad q hqS).1.trans (by dsimp [K]; linarith)
  have hedgeQ : ∀ u ∈ Icc u₁ p.1, |partialU Q (partialU Q φ) (u,v₁)| ≤ A := by
    intro u huq
    have hq : (u,v₁) ∈ Q := ⟨huq,le_rfl,hv'.le⟩
    rw [(gt22_restrictSecond hs.2.1 hQD hQ hφ2 hq).2.2.1]
    exact hedge (u,v₁) (Or.inr ⟨⟨huq.1,huq.2.trans hpR.1.2⟩,rfl⟩)
  have hpp : p ∈ Q := ⟨⟨hpR.1.1,le_rfl⟩,hpR.2.1,le_rfl⟩
  have hh := hrect Λ u₁ p.1 v₁ p.2 hu' hv' Ω r φ hsol hj A hA hedgeQ p hpp
  rw [(gt22_restrictSecond hs.2.1 hQD hQ hφ2 hpp).2.2.1] at hh
  exact hh.trans (mul_le_mul
    (by gcongr; exact hpR.2.2)
    (Real.exp_le_exp.mpr (by gcongr; exact hpR.2.2))
    (Real.exp_pos _).le (by positivity))

end CriticalCollapse.GtCore148
