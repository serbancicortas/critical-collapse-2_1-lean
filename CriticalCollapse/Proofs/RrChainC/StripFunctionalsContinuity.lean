module

public import CriticalCollapse.Proofs.RrChainC.StripBootstrapFunctionals
public import CriticalCollapse.Proofs.RrChainC.StripPastScalarRegularity

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10; BS2):
the four actual normalized functionals are continuous on the ambient
strip solution domain. Both approximate geometric coefficients use the
actual outgoing traces; their continuity and positive denominators are
derived here. Scalar-error regularity comes from the characteristic
projections. No continuity premise for a bootstrap functional is added. -/
theorem strip2B_functionalsContinuous {D : Set (ℝ × ℝ)}
    {uIn uEnd VEnd Λ a b d1 d2 z M : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {gEnd rVEnd : ℝ → ℝ} (hEnd : uEnd < 0) (hb : 0 ≤ b) (hM : 0 < M)
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD : D ⊆ strip2 uIn uEnd VEnd)
    (hpast : ∀ p ∈ D, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D)
    (hOut : ∀ v ∈ Icc VEnd 0, (uEnd,v) ∈ D)
    (hrV : ∀ p ∈ D, 0 < partialV D r p)
    (hdata : ∀ v ∈ Icc VEnd 0,
      gEnd v = Ω (uEnd,v)/partialV D r (uEnd,v) ∧ rVEnd v = partialV D r (uEnd,v)) :
    ∀ i, ContinuousOn (stripBootstrapFunctionals D uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd i) D := by
  have hneg (p : ℝ × ℝ) (hp : p ∈ D) : p.1 < 0 := (hD hp).2.1.trans_lt hEnd
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| := abs_pos.mpr (hneg p hp).ne
  have hpow (d : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^d) D :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hU p hp).ne')
  have hOp := hsol.2.2.2.2.2.1
  have hOc := hsol.2.2.1.continuousOn
  have hrVc := (contDiffOn_partialV (n := 1)
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn
  have hgc : ContinuousOn (fun p => Ω p/partialV D r p) D :=
    hOc.div hrVc (fun p hp => (hrV p hp).ne')
  have hGp (v : ℝ) (hv : v ∈ Icc VEnd 0) : 0 < gEnd v := by
    rw [(hdata v hv).1]
    exact div_pos (hOp _ (hOut v hv)) (hrV _ (hOut v hv))
  have hRp (v : ℝ) (hv : v ∈ Icc VEnd 0) : 0 < rVEnd v := by
    rw [(hdata v hv).2]
    exact hrV _ (hOut v hv)
  have hGc : ContinuousOn gEnd (Icc VEnd 0) :=
    (hgc.comp (continuous_const.prodMk continuous_id).continuousOn hOut).congr
      (fun v hv => (hdata v hv).1)
  have hRc : ContinuousOn rVEnd (Icc VEnd 0) :=
    (hrVc.comp (continuous_const.prodMk continuous_id).continuousOn hOut).congr
      (fun v hv => (hdata v hv).2)
  have hmap : MapsTo (fun p : ℝ × ℝ => p.2) D (Icc VEnd 0) := fun p hp => (hD hp).2.2
  have hG2 := hGc.comp continuous_snd.continuousOn hmap
  have hR2 := hRc.comp continuous_snd.continuousOn hmap
  have hden : ContinuousOn (fun p : ℝ × ℝ => |uEnd|^b/gEnd p.2) D :=
    continuousOn_const.div hG2 (fun p hp => (hGp p.2 (hmap hp)).ne')
  have hdenp (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |uEnd|^b/gEnd p.2 :=
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hEnd.ne) _) (hGp p.2 (hmap hp))
  have hwc : ContinuousOn (stripInvGammaWeight Λ b uEnd gEnd) D :=
    hden.add (((hpow (b+2)).sub continuousOn_const).const_mul _)
  have hwp (p : ℝ × ℝ) (hp : p ∈ D) : 0 < stripInvGammaWeight Λ b uEnd gEnd p :=
    (approximateSolutionStrip_gamma_pos (Λ := Λ) hb (hD hp).2.1 hEnd (hGp p.2 (hmap hp))).1
  have hgac : ContinuousOn (stripGammaA Λ b uEnd gEnd) D :=
    (hpow b).div hwc (fun p hp => (hwp p hp).ne')
  have hgap (p : ℝ × ℝ) (hp : p ∈ D) : 0 < stripGammaA Λ b uEnd gEnd p :=
    (approximateSolutionStrip_gamma_pos (Λ := Λ) hb (hD hp).2.1 hEnd (hGp p.2 (hmap hp))).2
  have hvac : ContinuousOn (stripDvRA Λ b uEnd gEnd rVEnd) D :=
    hR2.mul (hwc.div hden (fun p hp => (hdenp p hp).ne'))
  have hvap (p : ℝ × ℝ) (hp : p ∈ D) : 0 < stripDvRA Λ b uEnd gEnd rVEnd p :=
    mul_pos (hRp p.2 (hmap hp)) (div_pos (hwp p hp) (hdenp p hp))
  have hec : ContinuousOn
      (fun p => |Real.log ((Ω p/partialV D r p)/stripGammaA Λ b uEnd gEnd p)|) D :=
    ((hgc.div hgac (fun p hp => (hgap p hp).ne')).log
      (fun p hp => (div_pos (div_pos (hOp p hp) (hrV p hp)) (hgap p hp)).ne')).abs
  have hevc : ContinuousOn
      (fun p => |Real.log (partialV D r p/stripDvRA Λ b uEnd gEnd rVEnd p)|) D :=
    ((hrVc.div hvac (fun p hp => (hvap p hp).ne')).log
      (fun p hp => (div_pos (hrV p hp) (hvap p hp)).ne')).abs
  have H := strip2B_scalarPastRegularity (a := a) (d1 := d1) (d2 := d2)
    hEnd hD hpast hsol.2.1 hsol.2.2.2.2.1
  have hnz (d : ℝ) (p : ℝ × ℝ) (hp : p ∈ D) : M*|p.1|^d ≠ 0 :=
    mul_ne_zero hM.ne' (Real.rpow_pos_of_pos (hU p hp) d).ne'
  have he3 := hec.div (continuousOn_const.mul (hpow z)) (hnz z)
  have he4 := hevc.div (continuousOn_const.mul (hpow z)) (hnz z)
  have hE1 := H.2.1.div_const M
  have hE2 := H.2.2.div_const M
  intro i
  fin_cases i
  · apply hE1.congr
    intro p _
    dsimp [stripBootstrapFunctionals]
    rw [mul_comm M,div_mul_eq_div_div]
  · apply hE2.congr
    intro p _
    dsimp [stripBootstrapFunctionals]
    rw [mul_comm M,div_mul_eq_div_div]
  · exact he3
  · exact he4

end CriticalCollapse.RrChainC
