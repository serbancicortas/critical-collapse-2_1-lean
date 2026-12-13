module

public import CriticalCollapse.Proofs.BnChainB.BackgroundJets
public import CriticalCollapse.Proofs.BnChainB.EarlyWeightDomains
public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 Elem NCData RrChainD Rrx294

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W3 and RR-F1-DOWNSTREAM §0).
The actual three log-radius-slope anomaly jets on the closed prescribed
cone segment are bounded on a compact epsilon interval. The derivative
domains include the centre and the negative matching seam. -/
theorem bncdW_compact_anomaly_trace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ {r : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 4 r (b0D uIn) →
      (∀ p ∈ b0D uIn, 0 < partialV (b0D uIn) r p) →
      ∀ εa εb : ℝ, 0 < εa → εb ≤ e →
      Icc εa εb ⊆ Ioo 0 (eps1 uIn) → -1 < uIn →
      ∃ A > 0, ∀ ε ∈ Icc εa εb, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        ∀ v ∈ Icc (uEps ε) (epsilonSeam (b0c n) Λ ε),
        |iteratedDerivWithin j (fun v' => ε*(2-ε) *
          Real.log (2 * partialV (b0D uIn) r (uEps ε,v')))
          (Icc (uEps ε) (epsilonSeam (b0c n) Λ ε)) v| ≤ A := by
  obtain ⟨U,hU,e,he,he16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨U,hU,e,he,he16,?_⟩
  intro uIn hu r hr hSlope εa εb ha hb hRange huOne
  let c := b0c n
  let S := epsilonSeam c Λ
  have hb1 : εb < 1 := lt_of_le_of_lt (hb.trans he16) (by norm_num)
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hEq : S = fun ε => vCurve ((1-ε)*c) Λ (uEps ε) := by
    funext ε
    simp only [S,epsilonSeam,vCurveEps,cEps,zEps,alphaEps,vCurve,zC,alphaC,
      neg_mul,Real.rpow_eq_pow]
  have hSc : ContinuousOn S (Icc εa εb) := by
    rw [hEq]
    exact (Prio18.bnc02_interfaces hc hΛ.ne ha hb1 n).1
  have hBounds (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε ∧
      uEps ε < S ε ∧ S ε < 0 := by
    have ha0 := (hRange hε).1
    have hInStrict : uIn < uEps ε :=
      ((bn01_between_iff hu.2 huOne ha0).mpr (hRange hε).2).1
    have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith [hu.1]
    obtain ⟨hFirst,hSecond,hThird,_,_⟩ :=
      hSeam uIn hu.2 hAbs ε ha0 (hε.2.trans hb) hInStrict
    exact ⟨hInStrict,hFirst,hSecond.trans hThird⟩
  obtain ⟨b,hb0,hBand⟩ := bncdW_first_strip_boundary isCompact_Icc hSc
    (fun ε hε => (hBounds ε hε).2.2.ne)
  let Q : Set (ℝ × ℝ) :=
    (Icc uIn (-b) ×ˢ Icc uIn (-b)) ∩ {p | p.1 ≤ p.2}
  have hQ : IsCompact Q :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hsub : Q ⊆ b0D uIn := fun p hp =>
    ⟨hp.1.1.1,hp.2,hp.1.2.2.trans_lt (neg_lt_zero.mpr hb0)⟩
  have hMem (ε : ℝ) (hε : ε ∈ Icc εa εb) (v : ℝ) (hv : v ∈ Icc (uEps ε) (S ε)) :
      (uEps ε,v) ∈ Q := by
    obtain ⟨hIn,_,hNeg⟩ := hBounds ε hε
    have hbS := hBand ε hε (S ε) le_rfl
    rw [abs_of_neg hNeg] at hbS
    have hvb : v ≤ -b := hv.2.trans (le_neg.mpr hbS)
    exact ⟨⟨⟨hIn.le,hv.1.trans hvb⟩,⟨hIn.le.trans hv.1,hvb⟩⟩,hv.1⟩
  let g : ℝ × ℝ → ℝ := fun p => Real.log (2 * partialV (b0D uIn) r p)
  have hD := uniqueDiffOn_b0D hu.2
  have hg : ContDiffOn ℝ 3 g (b0D uIn) :=
    (contDiffOn_const.mul (Calc.contDiffOn_partialV hD hr)).log
      (fun p hp => (mul_pos (by norm_num) (hSlope p hp)).ne')
  obtain ⟨A,hA,hJet⟩ := bncdTU_compact_field_jets (F := fun _ => g) hD hQ hsub (fun _ => hg)
  refine ⟨A,hA,?_⟩
  intro ε hε j _ hj v hv
  have hFactor : |ε*(2-ε)| ≤ 1 := by
    have hε0 : 0 ≤ ε := (ha.trans_le hε.1).le
    have hε1 : ε ≤ 1 := hε.2.trans hb1.le
    rw [abs_of_nonneg (mul_nonneg hε0 (by linarith : 0 ≤ 2-ε))]
    nlinarith [sq_nonneg (1-ε)]
  change |iteratedDerivWithin j (fun v' => ε*(2-ε)*g (uEps ε,v'))
    (Icc (uEps ε) (S ε)) v| ≤ A
  rw [iteratedDerivWithin_const_mul_field,abs_mul,
    bncdTU_slice_jet hD (uniqueDiffOn_Icc (hBounds ε hε).2.1) (uEps ε)
      (fun y hy => hsub (hMem ε hε y hy)) j (hg.of_le (by exact_mod_cast hj)) v hv]
  exact (mul_le_of_le_one_left (abs_nonneg _) hFactor).trans (hJet 0 j hj _ (hMem ε hε v hv))

end CriticalCollapse.BnChainB
