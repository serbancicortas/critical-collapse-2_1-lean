module

public import CriticalCollapse.Proofs.GtCore148.HigherTransport

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2 GtMisc DoubleNull CtxHol MeasureTheory intervalIntegral

/-- Graph node GT-22#higher-order-induction:
the symmetric pure second scalar transport estimate, on any size rectangle.
The Gronwall coefficient precedes the fields and their edge second jets. -/
theorem gt22_scalarSecond_rectangle_v (r₀ K : ℝ) (hr₀ : 0 < r₀) :
    ∃ M ≥ 0, ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution 2 Λ Q Ω2 r φ →
      (∀ p ∈ Q, scalarJetV Q r φ p ∈ scalarJetBox r₀ K) →
      ∀ S ≥ 0, (∀ v ∈ Icc v₀ v₁,
        |partialV Q (partialV Q φ) (u₀,v)| ≤ S) →
      ∀ p ∈ Q, |partialV Q (partialV Q φ) p| ≤
        (S+(u₁-u₀)*M)*Real.exp (M*(u₁-u₀)) := by
  obtain ⟨M, hM, hMb, _⟩ := ctxHol_scalarCoefficients_uniform r₀ K hr₀
  refine ⟨M,hM,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv Ω2 r φ
  dsimp only
  intro hsol hj S hS hedge p hp
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hr : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have h := (hj p hp).2
    change r₀ ≤ r p at h
    exact hr₀.trans_le h
  have hcoeff : ∀ p ∈ Q,
      |-(partialU Q r p / (2 * r p))| ≤ M ∧ |phiSourceV Q r φ p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [ctxHol_scalarJetV_coefficients] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hφvv : ContinuousOn (partialV Q (partialV Q φ)) Q :=
    (Calc.contDiffOn_iterate_partialV hsol.2.1 2 0 (by simpa using hsol.2.2.2.2.1)).continuousOn
  have htrans : ∀ p ∈ Q, partialV Q (partialV Q φ) p =
      iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) p.2 +
        ∫ t in u₀..p.1, partialV Q (phiForcing Q r φ) (t,p.2) := by
    simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le, Function.iterate_succ_apply,
      Function.iterate_zero_apply] using (ctxHol_phi_transports hu.ne hv.ne
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hsol)
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hr) 1 le_rfl).2
  have hbase := htrans (u₀,p.2) ⟨⟨le_rfl,hu.le⟩,hp.2⟩
  simp only [integral_same, add_zero] at hbase
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g Q) :
      ContinuousOn (fun t => g (t,p.2)) (Icc u₀ u₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨ht,hp.2⟩)
  have hint : Q ⊆ closure (interior Q) := by
    have hcv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
    have hne : (interior Q).Nonempty := by
      simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using GGGou2.rectangle_interior_nonempty hu.ne hv.ne
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have heq : ∀ t ∈ Icc u₀ u₁,
      partialV Q (partialV Q φ) (t,p.2) = partialV Q (partialV Q φ) (u₀,p.2) +
        ∫ s in u₀..t, (-(partialU Q r (s,p.2)/(2*r (s,p.2)))*
          partialV Q (partialV Q φ) (s,p.2)+phiSourceV Q r φ (s,p.2)) := by
    intro t ht
    rw [htrans (t,p.2) ⟨ht,hp.2⟩, hbase]
    congr 1
    apply integral_congr
    intro s hs
    have hs' : s ∈ Icc u₀ u₁ := by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1,hs.2.trans ht.2⟩
    exact ctxHol_phiForcing_partialV hsol hr hint ⟨hs',hp.2⟩
  
  have hh := ctxHol_linear_sup (hc _ hφvv) (hc _ hreg.2.2.1.continuousOn)
    (hc _ hreg.2.2.2.continuousOn) hM hM
    (fun t ht => (hcoeff (t,p.2) ⟨ht,hp.2⟩).1)
    (fun t ht => (hcoeff (t,p.2) ⟨ht,hp.2⟩).2)
    (hedge p.2 hp.2) heq p.1 hp.1
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1.2 _) hM))
    (by positivity))

/-- Graph node GT-22#higher-order-induction:
pure outgoing scalar second derivatives are bounded on every original past
subset S, with the same source dependence of the Gronwall coefficient. -/
theorem gt22_scalarSecond_v_past (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → RectanglePast D S u₁ u₂ v₁ v₂ →
      u₁ ≤ u₂ → v₁ ≤ v₂ → (∀ p ∈ S, r₀ ≤ r p) →
      FirstOrderBound D S C Ω r φ →
      ∀ A ≥ 0, (∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D (partialV D φ) p| ≤ A) →
      ∀ p ∈ S, |partialV D (partialV D φ) p| ≤
        (A+(u₂-u₁)*M)*Real.exp (M*(u₂-u₁)) := by
  let K := C+|Λ|/2*C^2
  obtain ⟨M,hM,hrect⟩ := gt22_scalarSecond_rectangle_v r₀ K hr₀
  refine ⟨M,hM,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb A hA hedge p hp
  have hboundA : A ≤ (A+(u₂-u₁)*M)*Real.exp (M*(u₂-u₁)) := by
    have hlen : 0 ≤ u₂-u₁ := sub_nonneg.mpr hu
    have hexp : 1 ≤ Real.exp (M*(u₂-u₁)) := Real.one_le_exp (by positivity)
    calc A = A*1 := by ring
         _ ≤ A*Real.exp (M*(u₂-u₁)) := mul_le_mul_of_nonneg_left hexp hA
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
  have hj : ∀ q ∈ Q, scalarJetV Q r φ q ∈ scalarJetBox r₀ K := by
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
    · change |partialV Q r q| ≤ K
      rw [er.2.1]; exact (hb.outgoingRadius q hqS).trans hK
    · change |partialU Q r q| ≤ K
      rw [er.1]; exact (hb.incomingRadius q hqS).trans hK
    · change |partialV Q φ q| ≤ K
      rw [ef.2.1]
      exact (show |partialV D φ q| ≤ C by linarith [hb.scalarGradient q hqS,abs_nonneg (partialU D φ q)]).trans hK
    · change |partialU Q φ q| ≤ K
      rw [ef.1]
      exact (show |partialU D φ q| ≤ C by linarith [hb.scalarGradient q hqS,abs_nonneg (partialV D φ q)]).trans hK
    · change |partialV Q (partialV Q r) q| ≤ K
      rw [er.2.2.2.2.2]; exact (hb.pureOutgoingRadius q hqS).trans hK
    · change |partialV Q (partialU Q r) q| ≤ K
      rw [er.2.2.2.2.1]
      exact (hrad q hqS).2.trans (by dsimp [K]; linarith)
  have hedgeQ : ∀ v ∈ Icc v₁ p.2, |partialV Q (partialV Q φ) (u₁,v)| ≤ A := by
    intro v hvq
    have hq : (u₁,v) ∈ Q := ⟨⟨le_rfl,hu'.le⟩,hvq⟩
    rw [(gt22_restrictSecond hs.2.1 hQD hQ hφ2 hq).2.2.2.2.2]
    exact hedge (u₁,v) (Or.inl ⟨rfl,⟨hvq.1,hvq.2.trans hpR.2.2⟩⟩)
  have hpp : p ∈ Q := ⟨⟨hpR.1.1,le_rfl⟩,hpR.2.1,le_rfl⟩
  have hh := hrect Λ u₁ p.1 v₁ p.2 hu' hv' Ω r φ hsol hj A hA hedgeQ p hpp
  rw [(gt22_restrictSecond hs.2.1 hQD hQ hφ2 hpp).2.2.2.2.2] at hh
  exact hh.trans (mul_le_mul
    (by gcongr; exact hpR.1.2)
    (Real.exp_le_exp.mpr (by gcongr; exact hpR.1.2))
    (Real.exp_pos _).le (by positivity))

end CriticalCollapse.GtCore148
