module

public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.RiiEps.FirstStripBackgroundSource
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond.BondiDifference

open Set B0 B0x287 Elem NCData O2Chain MiscBGB

set_option autoImplicit false

/-- Identify the arbitrary standing background in the skeleton with the landed
canonical negative background before applying its upper radius row. -/
theorem backgroundOutgoingRadius (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∃ A > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ O rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) O rb φb →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n O) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioc 0 E, ∀ p ∈ RrChainC.firstStrip (b0c n) Λ uIn ε, p ∈ b0D uIn →
      chartVPartial n ((b0c n)^2) (b0D uIn) (rb ∘ toUV n) p ≤
        A*(|p.1|^(b0c n^2+2)+|b0Vchart n p.2|^(2*(n:ℝ)-1)) := by
  obtain ⟨U,hU,_,hUS,E,hE,_,A,hA,hrows⟩ := RiiEps.first_strip_background_on_source hn hΛ
  refine ⟨U,hU,E,hE,A,hA,?_⟩
  intro uIn hu V₀ hV₀ O rb φb hsol hcenter ε hε p hp hpD
  let D := toUV n '' b0D uIn
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUS).trans hu.1,hu.2⟩
  have hcanonical := Prio12.rr64A_standingBackgroundNegative hn hΛ huS hV₀ hsol hcenter
  have hDsol := bgSource_common_chart_solution hn hΛ uIn huS 3 (by norm_num)
  have hmap : D ⊆ b0P n uIn V₀ := by
    intro z hz
    rw [show D = _ from toUV_image_b0D (by omega : 1 ≤ n) uIn] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.le.trans hV₀.le⟩
  have hEq : EqOn rb (bgCommonRadius hn hΛ uIn) D := by
    rintro z ⟨q,hq,rfl⟩
    unfold bgCommonRadius
    have he := (background_power_chart 4 hn).leftInvOn hq.2.2
    change b0vOfV n (b0Vchart n q.2) = q.2 at he
    change rb (toUV n q) = bgSourceRadius hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
    rw [he]
    exact (hcanonical q hq).2.1
  have hpChart : toUV n p ∈ D := ⟨p,hpD,rfl⟩
  have hpSource : toUV n p ∈ RiiEps.firstStripSourceDomain n Λ uIn ε := by
    rw [RiiEps.first_strip_source_eq_image (by omega : 1 ≤ n) hΛ]
    exact ⟨p,⟨hp.1,hp.2⟩,rfl⟩
  have hUpper := ((hrows ε uIn hε.1 hε.2 hu).1 _ hpSource).2.2.2.2.2.1
  have hDerivative := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).2 p hpD
  have hRes := Model2.partialV_subset hmap hDsol.2.1 hpChart
    (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmap hpChart))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hbase : |b0VGamma n p.2|^(2*(n:ℝ)-1) = |p.2|^(b0c n^2) := by
    rw [b0VGamma,b0Vchart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _),b0Par_c_sq n hn]
    congr 1
    field_simp
  change partialV (b0D uIn) (rb ∘ toUV n) p = _ at hDerivative
  rw [hbase,← hRes,Calc.partialV_congr hEq hpChart] at hDerivative
  unfold chartVPartial
  have hj : 0 < 2*(n:ℝ)*|p.2|^(b0c n^2) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hpD.2.2.ne) _)
  rw [hDerivative,mul_div_cancel₀ _ hj.ne']
  exact hUpper

end CriticalCollapse.Cond.BondiDifference
