module

public import CriticalCollapse.Proofs.BnChainB.ThirdSources
public import CriticalCollapse.Proofs.BnChainB.SecondJets

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set MeasureTheory Function

/-- Graph node BNCD-TU, characteristic comparison at any source
order 1-3 (BNCD-CLOSE §3.6). This analytic step derives the summed
integral inequality from the actual commuted field identities. -/
theorem bncdTU_characteristic_order_bound {Λ A B C L a b c d : ℝ} {k : ℕ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hab : a ≤ b) (hcd : c < d) (hL : b-a ≤ L)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hr : ∀ p ∈ D, r p ≠ 0)
    (hsub : Icc a b ×ˢ Icc c d ⊆ D)
    (hdata : ∀ ξ ∈ Icc c d,
      |((partialV D)^[k] r) (b,ξ)|+|((partialV D)^[k] φ) (b,ξ)|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) (b,ξ)| ≤ C)
    (hsource : ∀ p ∈ Icc a b ×ˢ Icc c d,
      |((partialV D)^[k-1] (fun q => (Λ/2)*Ω q*r q)) p|+
      |((partialV D)^[k-1] (scalarWaveSource D r φ)) p|+
      |((partialV D)^[k-1] (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)) p| ≤
        A*(|((partialV D)^[k] r) p|+|((partialV D)^[k] φ) p|+
          |((partialV D)^[k] (fun q => Real.log (Ω q))) p|)+B) :
    ∀ p ∈ Icc a b ×ˢ Icc c d,
      |((partialV D)^[k] r) p|+|((partialV D)^[k] φ) p|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) p| ≤ (C+L*B)*Real.exp (A*L) := by
  have hD := hs.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ3 := hs.2.2.2.2.1
  have hΩ2 : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hUr : ContDiffOn ℝ 2 (partialU D r) D := Calc.contDiffOn_partialU hD hr3
  have hVr : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hD hr3
  have hUp : ContDiffOn ℝ 2 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ3
  have hVp : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ3
  have hGc : ContDiffOn ℝ 2 (scalarWaveSource D r φ) D :=
    ((hUr.mul hVp).add (hVr.mul hUp)).neg.div
      (contDiffOn_const.mul (hr3.of_le (by norm_num)))
      (fun p hp => mul_ne_zero (by norm_num) (hr p hp))
  let F : Fin 3 → ℝ × ℝ → ℝ := ![(partialV D)^[k] r,
    (partialV D)^[k] φ,(partialV D)^[k] (fun q => Real.log (Ω q))]
  let H : Fin 3 → ℝ × ℝ → ℝ := ![(partialV D)^[k-1] (fun q => (Λ/2)*Ω q*r q),
    (partialV D)^[k-1] (scalarWaveSource D r φ),
    (partialV D)^[k-1] (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)]
  have hFc (i : Fin 3) : ContinuousOn (F i) D := by
    have hjet (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f D) :
        ContinuousOn ((partialV D)^[k] f) D := by
      exact (Calc.contDiffOn_iterate_partialV hD k 0
        (hf.of_le (by exact_mod_cast (show 0+k ≤ 3 by omega)))).continuousOn
    fin_cases i
    · exact hjet r hr3
    · exact hjet φ hφ3
    · exact hjet _ hlog
  have hHc (i : Fin 3) : ContinuousOn (H i) D := by
    have hjet (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f D) :
        ContinuousOn ((partialV D)^[k-1] f) D := by
      exact (Calc.contDiffOn_iterate_partialV hD (k-1) 0
        (hf.of_le (by exact_mod_cast (show 0+(k-1) ≤ 2 by omega)))).continuousOn
    fin_cases i
    · exact hjet _ ((contDiffOn_const.mul hΩ2).mul (hr3.of_le (by norm_num)))
    · exact hjet _ hGc
    · exact hjet _ ((hUp.neg.mul hVp).add (contDiffOn_const.mul hΩ2))
  intro p hp
  have hline : MapsTo (fun t => (t,p.2)) (Icc a b) D := fun _ ht => hsub ⟨ht,hp.2⟩
  have hFline (i : Fin 3) : ContinuousOn (fun t => F i (t,p.2)) (Icc a b) :=
    (hFc i).comp (continuous_id.prodMk continuous_const).continuousOn hline
  have hHline (i : Fin 3) : ContinuousOn (fun t => H i (t,p.2)) (Icc a b) :=
    (hHc i).comp (continuous_id.prodMk continuous_const).continuousOn hline
  have hboundary : ∑ i, |F i (b,p.2)| ≤ C := by
    simpa [F,Fin.sum_univ_succ,add_assoc] using hdata p.2 hp.2
  have hid : ∀ t ∈ Icc a b, ∀ i, F i (t,p.2) = F i (b,p.2)-∫ s in t..b, H i (s,p.2) := by
    intro t ht i
    have hsubt : Icc t b ×ˢ Icc c d ⊆ D := by
      intro q hq
      exact hsub ⟨⟨ht.1.trans hq.1.1,hq.1.2⟩,hq.2⟩
    have hh := bncdTU_field_integrals hs hr ht.2 hcd hsubt k hk1 hk3 p.2 hp.2
    fin_cases i
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  have hbound : ∀ t ∈ Icc a b, (∑ i, |H i (t,p.2)|) ≤ A*(∑ i, |F i (t,p.2)|)+B := by
    intro t ht
    simpa [F,H,Fin.sum_univ_succ,add_assoc] using hsource (t,p.2) ⟨ht,hp.2⟩
  have hh := bncdTU_sum_integral_bound hab hA hB hC hL hFline hHline hboundary hid hbound p.1 hp.1
  simpa [F,Fin.sum_univ_succ,add_assoc] using hh

/-- Graph node BNCD-TU, closing the order-two/order-three induction
on the actual fields (BNCD-CLOSE §3.6). Both PDE remainder estimates
and both Gronwall inequalities are derived internally. The first and
second source jets determine the third-jet coefficients; no fourth
scalar or lapse derivative and no unknown-jet bound is a premise. -/
theorem bncdTU_two_three_from_fields (Λ m M C L : ℝ)
    (hm : 0 < m) (hM : 1 ≤ M) (hC : 0 ≤ C) :
    ∃ N > 0, ∀ (a b c d : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    a ≤ b → c < d → b-a ≤ L →
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    Icc a b ×ˢ Icc c d ⊆ D → (∀ p ∈ D, m ≤ r p) →
    (∀ p ∈ D, |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
      |partialU D φ p| ≤ M ∧ |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ ξ ∈ Icc c d, ∀ k : ℕ, 2 ≤ k → k ≤ 3 →
      |((partialV D)^[k] r) (b,ξ)|+|((partialV D)^[k] φ) (b,ξ)|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) (b,ξ)| ≤ C) →
    ∀ p ∈ Icc a b ×ˢ Icc c d, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |((partialV D)^[k] r) p|+|((partialV D)^[k] φ) p|+
      |((partialV D)^[k] (fun q => Real.log (Ω q))) p| ≤ N := by
  obtain ⟨N₂,hN₂,hsecondUniform⟩ := bncdTU_second_jets Λ m M C L hm hM hC
  let M' := max M N₂
  have hM' : 1 ≤ M' := hM.trans (le_max_left _ _)
  obtain ⟨A,hA,B,hB,hthirdSource⟩ := bncdTU_third_source_bound Λ m M' hm hM'
  let N := max (3*M) (max N₂ ((C+L*B)*Real.exp (A*L)))
  refine ⟨N,hN₂.trans_le ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro a b c d D Ω r φ hab hcd hL hs hcl hsub hr hb hdata
  have hdata2 : ∀ ξ ∈ Icc c d,
      |partialV D (partialV D r) (b,ξ)|+|partialV D (partialV D φ) (b,ξ)|+
      |partialV D (partialV D (fun q => Real.log (Ω q))) (b,ξ)| ≤ C := by
    intro ξ hξ
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply]
      using hdata ξ hξ 2 (by norm_num) (by norm_num)
  have hsecond := hsecondUniform a b c d D Ω r φ hab hcd hL hs hcl hsub hr hb hdata2
  have hNZ : ∀ p ∈ D, r p ≠ 0 := fun p hp => (hm.trans_le (hr p hp)).ne'
  have hsource : ∀ p ∈ Icc a b ×ˢ Icc c d,
      |((partialV D)^[3-1] (fun q => (Λ/2)*Ω q*r q)) p|+
      |((partialV D)^[3-1] (scalarWaveSource D r φ)) p|+
      |((partialV D)^[3-1] (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)) p| ≤
        A*(|((partialV D)^[3] r) p|+|((partialV D)^[3] φ) p|+
          |((partialV D)^[3] (fun q => Real.log (Ω q))) p|)+B := by
    intro p hp
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hb p (hsub hp)
    have h2jets := hsecond p hp
    have hjetBound :
        |r p| ≤ M' ∧ |Ω p| ≤ M' ∧ |partialU D r p| ≤ M' ∧ |partialU D φ p| ≤ M' ∧
        |partialV D r p| ≤ M' ∧ |partialV D φ p| ≤ M' ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ M' ∧
        |partialV D (partialV D r) p| ≤ M' ∧ |partialV D (partialV D φ) p| ≤ M' ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ M' := by
      refine ⟨h0.trans (le_max_left _ _),h1.trans (le_max_left _ _),h2.trans (le_max_left _ _),
        h3.trans (le_max_left _ _),h4.trans (le_max_left _ _),h5.trans (le_max_left _ _),
        h6.trans (le_max_left _ _),?_,?_,?_⟩ <;>
        nlinarith [le_max_right M N₂,abs_nonneg (partialV D (partialV D r) p),
          abs_nonneg (partialV D (partialV D φ) p),
          abs_nonneg (partialV D (partialV D (fun q => Real.log (Ω q))) p)]
    have hh := hthirdSource D Ω r φ hs hcl hNZ p (hsub hp) (hr p (hsub hp)) hjetBound
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    nlinarith [mul_nonneg hA.le
      (abs_nonneg (partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p))]
  have hthird := bncdTU_characteristic_order_bound (k := 3) (by norm_num) (by norm_num)
    hA.le hB.le hC hab hcd hL hs hNZ hsub
    (fun ξ hξ => hdata ξ hξ 3 (by norm_num) (by norm_num)) hsource
  intro p hp k hk1 hk3
  interval_cases k
  · have hb' := hb p (hsub hp)
    have hh : |partialV D r p|+|partialV D φ p|+
        |partialV D (fun q => Real.log (Ω q)) p| ≤ 3*M := by
      linarith [hb'.2.2.2.2.1,hb'.2.2.2.2.2.1,hb'.2.2.2.2.2.2]
    exact hh.trans (le_max_left _ _)
  · exact (hsecond p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hthird p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

end CriticalCollapse.BnChainB
