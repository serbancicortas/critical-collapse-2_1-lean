module

public import CriticalCollapse.Proofs.RrChainC.StripBootstrapEdges

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1, 2.10, scalar BS1):
both scalar energies vanish on both data edges of any backward-past
test set. All partials belong to the ambient domain D. Collapsed
intervals are handled before any trace derivative is taken. -/
theorem strip2B_testSetEnergyEdges {D S : Set (ℝ × ℝ)} {uIn uEnd VEnd a : ℝ}
    {φ : ℝ × ℝ → ℝ} (hEnd : uEnd < 0) (hSD : S ⊆ D)
    (hS : S ⊆ strip2 uIn uEnd VEnd)
    (hpast : ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S) :
    let ψ := stripPsi uEnd VEnd φ
    let f := partialU D ψ
    let g := partialV D ψ
    ∀ p ∈ S, p.1 = uEnd ∨ p.2 = VEnd →
      ((∫ t in VEnd..p.2, g (p.1,t)^2) +
        (∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s|⁻¹ * g (s,t)^2) = 0) ∧
      ((∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) = 0) := by
  intro ψ f g p hp hedge
  have hs := hS hp
  rcases hedge with hU | hV
  · have hzero : (∫ t in VEnd..p.2, g (uEnd,t)^2) = 0 := by
      rcases hs.2.2.1.eq_or_lt with hv | hv
      · simp [← hv]
      rw [← intervalIntegral.integral_zero (a := VEnd) (b := p.2)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hv.le] at ht
      have hz := RiiEps.vertical_zero_partial (f := ψ) hv
        (fun v hv => hSD (hpast p hp ⟨⟨by rw [hU],le_rfl⟩,hv⟩))
        (fun v _ => by
          dsimp [ψ,stripPsi,stripPhiA]
          rw [div_self (abs_pos.mpr hEnd.ne).ne',Real.sqrt_one]
          ring) ht
      change g (uEnd,t)^2 = 0
      simp only [g,hz,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    simp only [hU,intervalIntegral.integral_same,hzero,add_zero]
    exact ⟨trivial,trivial⟩
  · have hzero : (∫ s in p.1..uEnd, |s|^a*f (s,VEnd)^2) = 0 := by
      rcases hs.2.1.eq_or_lt with hu | hu
      · simp [hu]
      rw [← intervalIntegral.integral_zero (a := p.1) (b := uEnd)]
      apply intervalIntegral.integral_congr
      intro s hs'
      rw [uIcc_of_le hu.le] at hs'
      have hz := RiiEps.horizontal_zero_partial (f := ψ) hu
        (fun v hv => hSD (hpast p hp ⟨hv,⟨le_rfl,by rw [hV]⟩⟩))
        (fun v _ => by simp [ψ,stripPsi,stripPhiA]) hs'
      change |s|^a*f (s,VEnd)^2 = 0
      simp only [f,hz,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
    simp only [hV,intervalIntegral.integral_same,intervalIntegral.integral_zero,add_zero,hzero]
    exact ⟨trivial,trivial⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.1, 2.10, outgoing BS1):
the prescribed outgoing gamma and radius-derivative traces make both
logarithmic errors exactly zero, also when the test set consists only
of data edges. This uses the literal strip approximation formulas. -/
theorem strip2B_testSetGeometricOutgoing {D : Set (ℝ × ℝ)}
    {uEnd V Λ b : ℝ} {Ω r : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ}
    (hEnd : uEnd < 0) (hG : 0 < gEnd V) (hR : 0 < rVEnd V)
    (hdata : Ω (uEnd,V)/partialV D r (uEnd,V) = gEnd V ∧
      partialV D r (uEnd,V) = rVEnd V) :
    Real.log ((Ω (uEnd,V)/partialV D r (uEnd,V))/stripGammaA Λ b uEnd gEnd (uEnd,V)) = 0 ∧
      Real.log (partialV D r (uEnd,V)/stripDvRA Λ b uEnd gEnd rVEnd (uEnd,V)) = 0 := by
  obtain ⟨hg,hr⟩ := approximateSolutionStrip_geometricData (Λ := Λ) (a := b)
    (rVEnd := rVEnd) hEnd hG
  rw [hdata.1,hdata.2,hg,hr,div_self hG.ne',div_self hR.ne',Real.log_one]
  exact ⟨rfl,rfl⟩

end CriticalCollapse.RrChainC
