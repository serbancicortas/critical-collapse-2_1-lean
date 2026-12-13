module

public import CriticalCollapse.Proofs.Cext206.GaugeGeometry

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull Loc4b

/-- Graph node CTX-GC: the exact logarithmic
lapse transformation for the source C³ diagonal gauge. -/
theorem ctxGc_logOmega2_gauge {G Gi : ℝ → ℝ}
    {Db : Set (ℝ × ℝ)} {I I' : Set ℝ} {Ω2 Ω2b : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hsub : Db ⊆ I ×ˢ I)
    (hΩ : ∀ q ∈ Db, Ω2 (G q.1, G q.2) =
      Ω2b q / (derivWithin G I q.1 * derivWithin G I q.2))
    (hΩpos : ∀ q ∈ Db, 0 < Ω2 (G q.1, G q.2))
    {q : ℝ × ℝ} (hq : q ∈ Db) :
    Real.log (Ω2b q) = Real.log (Ω2 (G q.1, G q.2)) +
      (Real.log (derivWithin G I q.1) + Real.log (derivWithin G I q.2)) := by
  have hqI := hsub hq
  have hd1 : 0 < derivWithin G I q.1 := hG.derivWithin_pos (by norm_num) hqI.1
  have hd2 : 0 < derivWithin G I q.2 := hG.derivWithin_pos (by norm_num) hqI.2
  have hden : derivWithin G I q.1 * derivWithin G I q.2 ≠ 0 := (mul_pos hd1 hd2).ne'
  have hbar : Ω2b q = Ω2 (G q.1, G q.2) *
      (derivWithin G I q.1 * derivWithin G I q.2) := by
    rw [hΩ q hq]
    field_simp
  rw [hbar, Real.log_mul (hΩpos q hq).ne' (mul_pos hd1 hd2).ne',
    Real.log_mul hd1.ne' hd2.ne']

/-- Graph node CTX-GC: the exact logarithmic
lapse transformation for the source C³ diagonal gauge. -/
theorem ctxGc_logOmega2_pullback {G Gi : ℝ → ℝ} {I I' : Set ℝ}
    {Db : Set (ℝ × ℝ)} {Ω2 Ω2b : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi I I') (hsub : Db ⊆ I ×ˢ I)
    (hΩ : ∀ p ∈ Db, Ω2 (G p.1, G p.2) =
      Ω2b p / (derivWithin G I p.1 * derivWithin G I p.2))
    (hΩpos : ∀ p ∈ Db, 0 < Ω2 (G p.1, G p.2))
    {q : ℝ × ℝ} (hq : q ∈ CentreExt.rhoTDomain Db) :
    Real.log (CentreExt.pullbackRhoT Ω2b q) =
      Real.log (CentreExt.pullbackRhoT Ω2 (diagonalGaugeRhoT G q)) +
        (Real.log (derivWithin G I (CentreExt.rhoTInv q).1) +
          Real.log (derivWithin G I (CentreExt.rhoTInv q).2)) := by
  have hp : CentreExt.rhoTInv q ∈ Db := hq
  have hlog := ctxGc_logOmega2_gauge hG hsub hΩ hΩpos hp
  have hcoord := congrArg CentreExt.rhoTInv (c3xGC_diagonalGaugeRhoT_eq G q)
  rw [CentreExt.rhoTInv_rhoTMap] at hcoord
  simpa only [CentreExt.pullbackRhoT_apply, hcoord] using hlog

end CriticalCollapse.Cext206.Gauge3
