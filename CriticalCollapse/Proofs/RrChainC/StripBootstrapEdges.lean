module

public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Proofs.Rrx294.StripBootstrap

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1, 2.10): the actual
approximation makes both scalar energies zero on both data edges.
The log gamma and log radius errors vanish on the outgoing cone,
where the corresponding geometric traces are the prescribed data.
This proves the zero-trace part of BS1 on the frozen strip domain. -/
theorem strip2B_bootstrapEdges {uIn uEnd VEnd Λ a b : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ}
    (hu : uIn < uEnd) (huEnd : uEnd < 0) (hVEnd : VEnd < 0) :
    let D := strip2 uIn uEnd VEnd
    let f := partialU D (stripPsi uEnd VEnd φ)
    let g := partialV D (stripPsi uEnd VEnd φ)
    let gamma := fun p => Ω p / partialV D r p
    (∀ V ∈ Icc VEnd 0, 0 < gEnd V ∧ 0 < rVEnd V ∧
      gamma (uEnd,V) = gEnd V ∧ partialV D r (uEnd,V) = rVEnd V) →
    (∀ V ∈ Icc VEnd 0,
      ((∫ t in VEnd..V, g (uEnd,t)^2) +
        (∫ s in uEnd..uEnd, ∫ t in VEnd..V, |s|⁻¹ * g (s,t)^2) = 0) ∧
      ((∫ s in uEnd..uEnd, |s|^a*f (s,V)^2) = 0) ∧
      Real.log (gamma (uEnd,V) / stripGammaA Λ b uEnd gEnd (uEnd,V)) = 0 ∧
      Real.log (partialV D r (uEnd,V) / stripDvRA Λ b uEnd gEnd rVEnd (uEnd,V)) = 0) ∧
    (∀ u ∈ Icc uIn uEnd,
      ((∫ t in VEnd..VEnd, g (u,t)^2) +
        (∫ s in u..uEnd, ∫ t in VEnd..VEnd, |s|⁻¹ * g (s,t)^2) = 0) ∧
      ((∫ s in u..uEnd, |s|^a*f (s,VEnd)^2) = 0)) := by
  intro D f g gamma hdata
  have hdomains : RiiEps.strip uIn uEnd VEnd = D := by
    ext p
    change ((uIn ≤ p.1 ∧ p.1 ≤ uEnd) ∧ (VEnd ≤ p.2 ∧ p.2 ≤ 0)) ↔
      (uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ 0)
    tauto
  have hgamma : ∀ V ∈ Icc VEnd 0, 0 < gamma (uEnd,V) := by
    intro V hV
    rw [(hdata V hV).2.2.1]
    exact (hdata V hV).1
  have hzero := RiiEps.riiE2Z (Λ := Λ) (a := b) φ gamma (partialV D r) hu huEnd hVEnd hgamma
  have hf (u : ℝ) (h : u ∈ Icc uIn uEnd) : f (u,VEnd) = 0 := by
    change partialU D (fun p => φ p - RiiEps.phiApprox uEnd VEnd φ p) (u,VEnd) = 0
    rw [← hdomains]
    exact (hzero.1 u h).2
  have hg (V : ℝ) (h : V ∈ Icc VEnd 0) : g (uEnd,V) = 0 := by
    change partialV D (fun p => φ p - RiiEps.phiApprox uEnd VEnd φ p) (uEnd,V) = 0
    rw [← hdomains]
    exact (hzero.2 V h).2.1
  constructor
  · intro V hV
    obtain ⟨hG,hR,hTraceG,hTraceR⟩ := hdata V hV
    have hadd := approximateSolutionStrip_geometricData (Λ := Λ) (a := b)
      (rVEnd := rVEnd) huEnd hG
    simp only [intervalIntegral.integral_same,add_zero]
    refine ⟨?_,trivial,?_,?_⟩
    · rw [← intervalIntegral.integral_zero (a := VEnd) (b := V)]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hV.1] at hv
      change g (uEnd,v)^2 = 0
      rw [hg v ⟨hv.1,hv.2.trans hV.2⟩]
      norm_num
    · rw [hTraceG,hadd.1,div_self hG.ne',Real.log_one]
    · rw [hTraceR,hadd.2,div_self hR.ne',Real.log_one]
  · intro u hU
    simp only [intervalIntegral.integral_same,intervalIntegral.integral_zero,add_zero]
    refine ⟨trivial,?_⟩
    rw [← intervalIntegral.integral_zero (a := u) (b := uEnd)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hU.2] at hs
    change |s|^a*f (s,VEnd)^2 = 0
    rw [hf s ⟨hU.1.trans hs.1,hs.2⟩]
    simp

end CriticalCollapse.RrChainC
