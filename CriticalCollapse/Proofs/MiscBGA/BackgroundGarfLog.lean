module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundLog
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.MiscBGA
open GarfExact

/-- Graph node BG-CEPS, Step 5: the actual
Garfinkle lapse has the source logarithmic expansion in the ratio s. -/
theorem bgCeps_garfinkleLog (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    let s := Real.sqrt (|p.2|/|p.1|)
    Real.log (gamma c p)=Real.log 2-2*c^2*Real.log (4*s)+4*c^2*Real.log (1+s) := by
  obtain ⟨ha,hb,_,_⟩ := garfExact_roots hp
  have hu : p.1 < 0 := hp.1.trans_lt hp.2
  intro s
  have hs : s=b p/a p := by
    dsimp only [s,a,b]
    rw [abs_of_neg hu,abs_of_neg hp.2,Real.sqrt_div (by linarith only [hp.2])]
  have hsp : 0 < s := by rw [hs]; positivity
  have hbase : base p=(1+s)^2/(4*s) := by
    dsimp only [base]
    rw [hs]
    field_simp
  rw [gamma,lapse,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,
    logLapse,hbase,Real.log_div (by positivity) (by positivity),Real.log_pow]
  ring

/-- Graph node BG-CEPS, B2: the exact
curve monomial and the source log expansion yield the log error relative
to the epsilon-dependent leading coefficient, without losing its exponent. -/
theorem bgCeps_leadingLog {U v K d de : ℝ} (hU : 0 < U)
    (hK : 0 < K) (hv : v=K*U^(de+2)) :
    Real.log ((2*4^(-2*d)*K^(-d))*U^(-d*(de+1)))=
      Real.log 2-2*d*Real.log (4*Real.sqrt (v/U)) := by
  have hvp : 0 < v := by rw [hv]; positivity
  have hs : 0 < Real.sqrt (v/U) := Real.sqrt_pos.mpr (div_pos hvp hU)
  rw [← bgCeps_curveExponent hU hK hv,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by norm_num),
    Real.log_rpow hs,Real.log_mul (by norm_num) hs.ne']
  ring

end CriticalCollapse.MiscBGA
