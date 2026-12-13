module

public import CriticalCollapse.Proofs.RrChainA.SignedTransport
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory

/-- Graph node RR-F1-L1, k=0 (RR-F1-DOWNSTREAM L65–66):
the signed zero-order transport estimate controls the exponential of the
renormalized lapse. The anomaly is subtracted inside the exponential,
and all derivatives in the transport identity are within the closed interval.
This is the analytic transport implication, not the source forcing bound. -/
theorem rrF1L1_zeroOrderTransport {u seam coeff bg H boundaryB bulkB : ℝ}
    {f forcing : ℝ → ℝ} (hu : u ≤ seam)
    (hderiv : ∀ t ∈ Icc u seam, HasDerivWithinAt f (forcing t) (Icc u seam) t)
    (hint : IntervalIntegrable forcing volume u seam)
    (hboundary : f seam = coeff*bg+H)
    (hbg : |coeff*bg| ≤ boundaryB)
    (hbulk : (∫ t in u..seam, |forcing t|) ≤ bulkB) :
    |Real.exp (f u-H)-1| ≤ Real.exp (boundaryB+bulkB)*(boundaryB+bulkB) := by
  have hren := (rrF1L1_transportBound hu hderiv hint hboundary hbg hbulk).1
  exact (Rrx294.rrP_exp_sub_one hren).trans
    (mul_le_mul_of_nonneg_left hren (Real.exp_pos _).le)

/-- Graph nodes RR-F1-L1/R63B-4, k=0 (RR-F1-DOWNSTREAM L65–66;
RR-63B-STEPS K4e): the actual positive squared lapse, renormalized by
exp(-H), obeys the exponential difference estimate. No formula-defined
lapse is substituted for the actual one. -/
theorem rrF1L1_normalizedLapseDifference {Ω G H M : ℝ}
    (hΩ : 0 < Ω) (hG : 0 < G) (hM : |Real.log Ω-Real.log G-H| ≤ M) :
    Ω*Real.exp (-H) = G*Real.exp (Real.log Ω-Real.log G-H) ∧
    |Ω*Real.exp (-H)-G| ≤ Real.exp M*G*|Real.log Ω-Real.log G-H| := by
  have he : Ω*Real.exp (-H) = G*Real.exp (Real.log Ω-Real.log G-H) := by
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log hΩ,Real.exp_log hG,Real.exp_neg]
    field_simp
  refine ⟨he,?_⟩
  rw [he,← mul_sub_one,abs_mul,abs_of_pos hG]
  have hh := mul_le_mul_of_nonneg_left (Rrx294.rrP_exp_sub_one hM) hG.le
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

/-- Graph node R63B-4, unsigned k=0 clause (RR-63B-STEPS K4e;
RR-F1-DOWNSTREAM L65–66): returning from the renormalized actual lapse
adds exactly an exponential multiple of the unsigned A0 anomaly. This
is the nonlinear comparison implication; the source A0 primitive and
its uniform bound are supplied by r63b4_absoluteSeamIntegral. -/
theorem r63b4_zeroOrderAnomaly {Ω G H A B : ℝ}
    (hG : 0 ≤ G) (hH : |H| ≤ A)
    (hren : |Ω*Real.exp (-H)-G| ≤ B) :
    |Ω-G| ≤ Real.exp A*B+Real.exp A*G*|H| := by
  have hid : Ω-G = (Ω*Real.exp (-H)-G)*Real.exp H+G*(Real.exp H-1) := by
    rw [Real.exp_neg]
    have hp := (Real.exp_pos H).ne'
    field_simp
    ring
  have he : Real.exp H ≤ Real.exp A := Real.exp_le_exp.mpr ((le_abs_self H).trans hH)
  have hB : 0 ≤ B := (abs_nonneg _).trans hren
  rw [hid]
  have ht := abs_add_le ((Ω*Real.exp (-H)-G)*Real.exp H) (G*(Real.exp H-1))
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos H),abs_of_nonneg hG] at ht
  have h1 := mul_le_mul hren he (Real.exp_pos H).le hB
  have h2 := mul_le_mul_of_nonneg_left (Rrx294.rrP_exp_sub_one hH) hG
  nlinarith only [ht,h1,h2]

end CriticalCollapse.RrChainA
