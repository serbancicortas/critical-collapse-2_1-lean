module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastEquation
public import CriticalCollapse.Proofs.RrChainC.StripIntegratingFactor

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the actual
edge-subtracted logarithmic gamma error has the backward integral
bound with coefficient one. The source forcing retains the incoming
datum, the two radius errors, both quadratic exponential remainders,
and the full mixed-lapse integral. The solution supplies the ODE,
continuity, coefficient sign, convergence, and zero terminal value. -/
theorem strip2B_actualA3PastIntegral {uIn uEnd VEnd VTop Λ a : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ}
    (ha : 0 ≤ a) (hΛ : Λ ≤ 0) (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hVEnd : VEnd < VTop)
    (hsol : IsDoubleNullSolution 2 Λ ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) Ω r φ)
    (hrV : ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop},
      0 < partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r p)
    (hGp : ∀ V ∈ Icc VEnd VTop, 0 < gEnd V)
    (hdata : ∀ V ∈ Icc VEnd VTop,
      Ω (uEnd,V)/partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r (uEnd,V) = gEnd V) :
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}
    let γ := fun p => Ω p/partialV D r p
    let γa := stripGammaA Λ a uEnd gEnd
    let e := fun p => Real.log (γ p/γa p)
    let k := fun p : ℝ × ℝ => (|Λ|/4)*|p.1| *γa p
    let F := fun p : ℝ × ℝ => (k p-k (p.1,VEnd))*e (p.1,VEnd) +
      (|Λ|/2)*(γ p*(r p-|p.1|/2)-γ (p.1,VEnd)*(r (p.1,VEnd)-|p.1|/2)) +
      (|Λ|/4)*|p.1| *(γa p*(Real.exp (e p)-1-e p)-
        γa (p.1,VEnd)*(Real.exp (e (p.1,VEnd))-1-e (p.1,VEnd))) +
      (∫ t in VEnd..p.2, Λ/2*Ω (p.1,t)-partialU D φ (p.1,t)*partialV D φ (p.1,t))
    ∀ p ∈ D, |e p-e (p.1,VEnd)| ≤ ∫ s in p.1..uEnd, |F (s,p.2)| := by
  intro D γ γa e k F
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hγ : ContinuousOn γ D := hsol.2.2.1.continuousOn.div hrv.continuousOn
    (fun p hp => (hrV p hp).ne')
  have hγp : ∀ p ∈ D, 0 < γ p := fun p hp =>
    div_pos (hsol.2.2.2.2.2.1 p hp) (hrV p hp)
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hlogU : ContDiffOn ℝ 1 (partialU D (fun q => Real.log (Ω q))) D :=
    contDiffOn_partialU hlog hsol.2.1
  intro p hp
  let J := Icc p.1 uEnd
  have hmap (V : ℝ) (hV : V ∈ Icc VEnd VTop) : ∀ s ∈ J, (s,V) ∈ D :=
    fun s hs => ⟨hp.1.trans hs.1,hs.2,hV⟩
  have hγa (V : ℝ) (hV : V ∈ Icc VEnd VTop) :
      ContinuousOn (fun s => γa (s,V)) J := by
    intro s hs
    exact ((approximateSolutionStrip_gammaODE (Λ := Λ) ha hs.2 huEnd
      (hGp V hV)).continuousWithinAt).mono
        (show J ⊆ Iio (0 : ℝ) from fun _ ht => ht.2.trans_lt huEnd)
  have hγap (V : ℝ) (hV : V ∈ Icc VEnd VTop) : ∀ s ∈ J, 0 < γa (s,V) :=
    fun s hs => (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hs.2 huEnd (hGp V hV)).2
  have he (V : ℝ) (hV : V ∈ Icc VEnd VTop) : ContinuousOn (fun s => e (s,V)) J :=
    ((hγ.comp (continuous_id.prodMk continuous_const).continuousOn (hmap V hV)).div
      (hγa V hV) (fun s hs => (hγap V hV s hs).ne')).log
        (fun s hs => (div_pos (hγp _ (hmap V hV s hs)) (hγap V hV s hs)).ne')
  have hk (V : ℝ) (hV : V ∈ Icc VEnd VTop) : ContinuousOn (fun s => k (s,V)) J :=
    (continuous_abs.continuousOn.const_mul (|Λ|/4)).mul (hγa V hV)
  have hpair (V : ℝ) (hV : V ∈ Icc VEnd VTop) :
      ContinuousOn (fun s => γ (s,V)*(r (s,V)-|s|/2)) J :=
    (hγ.comp (continuous_id.prodMk continuous_const).continuousOn (hmap V hV)).mul
      ((hsol.2.2.2.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (hmap V hV)).sub
        (continuous_abs.continuousOn.div_const 2))
  have hquad (V : ℝ) (hV : V ∈ Icc VEnd VTop) :
      ContinuousOn (fun s => γa (s,V)*(Real.exp (e (s,V))-1-e (s,V))) J :=
    (hγa V hV).mul
      (((Real.continuous_exp.comp_continuousOn (he V hV)).sub continuousOn_const).sub (he V hV))
  have hI (V : ℝ) (hV : V ∈ Icc VEnd VTop) : ContinuousOn
      (fun s => ∫ t in VEnd..V, Λ/2*Ω (s,t)-partialU D φ (s,t)*partialV D φ (s,t)) J := by
    have HC := (hlogU.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (hmap V hV)).sub
      (hlogU.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (hmap VEnd ⟨le_rfl,hVEnd.le⟩))
    apply HC.congr
    intro s hs
    exact (strip2B_actualLapsePastDifference huIn hVEnd hsol (s,V) (hmap V hV s hs)).symm
  have hV : p.2 ∈ Icc VEnd VTop := ⟨hp.2.2.1,hp.2.2.2⟩
  have hN : VEnd ∈ Icc VEnd VTop := ⟨le_rfl,hVEnd.le⟩
  have hF : ContinuousOn (fun s => F (s,p.2)) J :=
    ((((hk p.2 hV).sub (hk VEnd hN)).mul (he VEnd hN)).add
      (((hpair p.2 hV).sub (hpair VEnd hN)).const_mul (|Λ|/2))).add
        ((continuous_abs.continuousOn.const_mul (|Λ|/4)).mul
          ((hquad p.2 hV).sub (hquad VEnd hN))) |>.add (hI p.2 hV)
  have hode : ∀ s ∈ Ioo p.1 uEnd, HasDerivAt
      (fun s => e (s,p.2)-e (s,VEnd))
      (k (s,p.2)*(e (s,p.2)-e (s,VEnd))+F (s,p.2)) s := by
    intro s hs
    have hh := strip2B_actualA3PastDifferenceODE ha hΛ huIn huEnd hVEnd hsol hrV hGp
      (s,p.2) (hmap p.2 hV s ⟨hs.1.le,hs.2.le⟩)
    have hd := (hh.mono (Icc_subset_Icc hp.1 le_rfl)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    convert hd using 1
    dsimp [F,k,e,γ,γa]
    ring
  have hzero : e (uEnd,p.2)-e (uEnd,VEnd) = 0 := by
    have h0 := strip2B_actualA3PastOutgoingZero (Λ := Λ) (a := a) huEnd hGp hdata p.2 hV
    have h1 := strip2B_actualA3PastOutgoingZero (Λ := Λ) (a := a) huEnd hGp hdata VEnd hN
    change e (uEnd,p.2) = 0 at h0
    change e (uEnd,VEnd) = 0 at h1
    rw [h0,h1,sub_self]
  exact strip2B_backwardIntegratingFactor hp.2.1 (hk p.2 hV) hF
    ((he p.2 hV).sub (he VEnd hN)) hode
    (fun s hs => mul_nonneg (mul_nonneg (by positivity) (abs_nonneg s))
      (hγap p.2 hV s hs).le) hzero p.1 ⟨le_rfl,hp.2.1⟩

end CriticalCollapse.RrChainC
