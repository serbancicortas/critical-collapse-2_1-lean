module

public import CriticalCollapse.Proofs.BnChainB.SecondSources
public import CriticalCollapse.Proofs.BnChainB.CommutedTransport
public import CriticalCollapse.Proofs.BnChainB.Transport

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set MeasureTheory

/-- Graph node BNCD-TU, summed characteristic integral comparison
(BNCD-CLOSE §3.6). Exact integral identities and a linear bound on the
sum of their sources imply Gronwall for the sum of all field jets. -/
theorem bncdTU_sum_integral_bound {ι : Type*} [Fintype ι]
    {a b A B C L : ℝ} {f g : ι → ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : b-a ≤ L)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hdata : ∑ i, |f i b| ≤ C)
    (hid : ∀ t ∈ Icc a b, ∀ i, f i t = f i b-∫ s in t..b, g i s)
    (hsource : ∀ t ∈ Icc a b, ∑ i, |g i t| ≤ A*(∑ i, |f i t|)+B) :
    ∀ t ∈ Icc a b, ∑ i, |f i t| ≤ (C+L*B)*Real.exp (A*L) := by
  have hfc : ContinuousOn (fun t => ∑ i, |f i t|) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => (hf i).abs)
  apply bncdTU_integral_bound hab hA hB hC hL hfc
  intro t ht
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
  have hgi (i : ι) : IntervalIntegrable (fun s => |g i s|) volume t b :=
    ((hg i).mono hsub).abs.intervalIntegrable_of_Icc ht.2
  have heach (i : ι) : |f i t| ≤ |f i b|+∫ s in t..b, |g i s| := by
    rw [hid t ht i]
    exact (abs_sub _ _).trans (add_le_add le_rfl
      (intervalIntegral.abs_integral_le_integral_abs (f := g i) ht.2))
  calc
    _ ≤ ∑ i, (|f i b|+∫ s in t..b, |g i s|) := Finset.sum_le_sum (fun i _ => heach i)
    _ = (∑ i, |f i b|)+∫ s in t..b, ∑ i, |g i s| := by
      rw [Finset.sum_add_distrib,intervalIntegral.integral_finsetSum (fun i _ => hgi i)]
    _ ≤ C+∫ s in t..b, A*(∑ i, |f i s|)+B := by
      apply add_le_add hdata
      apply intervalIntegral.integral_mono_on ht.2
        ((continuousOn_finsetSum _ (fun i _ => ((hg i).mono hsub).abs)).intervalIntegrable_of_Icc ht.2)
        ((((hfc.mono hsub).const_mul A).add continuousOn_const).intervalIntegrable_of_Icc ht.2)
      intro s hs
      exact hsource s (hsub hs)

/-- Graph node BNCD-TU, actual second-xi jets on a closed source
rectangle (BNCD-CLOSE §3.6). The remainder bound and integral inequality
are derived internally from the frozen equations. The constant is
chosen before the rectangle, source domain, solution fields and point.
The only data bound is the source second jet on the outgoing edge. -/
theorem bncdTU_second_jets (Λ m M C L : ℝ)
    (hm : 0 < m) (hM : 1 ≤ M) (hC : 0 ≤ C) :
    ∃ N > 0, ∀ (a b c d : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    a ≤ b → c < d → b-a ≤ L →
    IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
    Icc a b ×ˢ Icc c d ⊆ D → (∀ p ∈ D, m ≤ r p) →
    (∀ p ∈ D, |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
      |partialU D φ p| ≤ M ∧ |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ M) →
    (∀ ξ ∈ Icc c d,
      |partialV D (partialV D r) (b,ξ)|+|partialV D (partialV D φ) (b,ξ)|+
      |partialV D (partialV D (fun q => Real.log (Ω q))) (b,ξ)| ≤ C) →
    ∀ p ∈ Icc a b ×ˢ Icc c d,
      |partialV D (partialV D r) p|+|partialV D (partialV D φ) p|+
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ N := by
  obtain ⟨A,hA,B,hB,hsource⟩ := bncdTU_second_source_bound Λ m M hm hM
  let N := max 1 ((C+L*B)*Real.exp (A*L))
  refine ⟨N,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro a b c d D Ω r φ hab hcd hL hs hcl hsub hr hb hdata
  have hD := hs.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ3 := hs.2.2.2.2.1
  have hΩ2 : ContDiffOn ℝ 2 Ω D := hs.2.2.1.of_le (by norm_num)
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hNZ : ∀ p ∈ D, r p ≠ 0 := fun p hp => (hm.trans_le (hr p hp)).ne'
  let F : Fin 3 → ℝ × ℝ → ℝ := ![partialV D (partialV D r),
    partialV D (partialV D φ),partialV D (partialV D (fun q => Real.log (Ω q)))]
  let H : Fin 3 → ℝ × ℝ → ℝ := ![partialV D (fun q => (Λ/2)*Ω q*r q),
    partialV D (scalarWaveSource D r φ),
    partialV D (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)]
  have hFc (i : Fin 3) : ContinuousOn (F i) D := by
    fin_cases i
    · exact (Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hr3)).continuousOn
    · exact (Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hφ3)).continuousOn
    · exact (Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hlog)).continuousOn
  have hUr : ContDiffOn ℝ 2 (partialU D r) D := Calc.contDiffOn_partialU hD hr3
  have hVr : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hD hr3
  have hUp : ContDiffOn ℝ 2 (partialU D φ) D := Calc.contDiffOn_partialU hD hφ3
  have hVp : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ3
  have hGc : ContDiffOn ℝ 2 (scalarWaveSource D r φ) D :=
    ((hUr.mul hVp).add (hVr.mul hUp)).neg.div
      (contDiffOn_const.mul (hr3.of_le (by norm_num)))
      (fun p hp => mul_ne_zero (by norm_num) (hNZ p hp))
  have hHc (i : Fin 3) : ContinuousOn (H i) D := by
    fin_cases i
    · exact (Calc.contDiffOn_partialV hD ((contDiffOn_const.mul hΩ2).mul
        (hr3.of_le (by norm_num)))).continuousOn
    · exact (Calc.contDiffOn_partialV hD hGc).continuousOn
    · exact (Calc.contDiffOn_partialV hD
        ((hUp.neg.mul hVp).add (contDiffOn_const.mul hΩ2))).continuousOn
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
    have hh := bncdTU_field_integrals hs hNZ ht.2 hcd hsubt 2 (by norm_num) (by norm_num) p.2 hp.2
    fin_cases i
    · simpa [F,H,Function.iterate_succ_apply] using hh.1
    · simpa [F,H,Function.iterate_succ_apply] using hh.2.1
    · simpa [F,H,Function.iterate_succ_apply] using hh.2.2
  have hbound : ∀ t ∈ Icc a b, (∑ i, |H i (t,p.2)|) ≤ A*(∑ i, |F i (t,p.2)|)+B := by
    intro t ht
    have hh := hsource D Ω r φ hs hcl hr hb (t,p.2) (hline ht)
    simp only [F,H,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero]
    nlinarith [mul_nonneg hA.le
      (abs_nonneg (partialV D (partialV D (fun q => Real.log (Ω q))) (t,p.2)))]
  have hh := bncdTU_sum_integral_bound hab hA.le hB.le hC hL hFline hHline hboundary hid hbound p.1 hp.1
  have he : |partialV D (partialV D r) p|+|partialV D (partialV D φ) p|+
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ (C+L*B)*Real.exp (A*L) := by
    simpa [F,Fin.sum_univ_succ,add_assoc] using hh
  exact he.trans (le_max_right _ _)

end CriticalCollapse.BnChainB
