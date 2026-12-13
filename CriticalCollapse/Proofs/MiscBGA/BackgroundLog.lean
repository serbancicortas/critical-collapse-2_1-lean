module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set

/-- Graph node BG-CEPS, B2 analytic step: the
Garfinkle log-lapse and the small comparison-curve ratio give the precise
log expansion with a coefficient independent of epsilon. -/
theorem bgCeps_logExpansion {gamma d s E S P : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hs : 0 ≤ s) (hsP : s ≤ S*P)
    (herr : |Real.log gamma-(Real.log 2-2*d*Real.log (4*s)+4*d*Real.log (1+s))| ≤ E*P) :
    |Real.log gamma-(Real.log 2-2*d*Real.log (4*s))| ≤ (E+4*S)*P := by
  have hsp : 0 < 1+s := by linarith
  have hl0 : 0 ≤ Real.log (1+s) := Real.log_nonneg (by linarith)
  have hls : Real.log (1+s) ≤ s := by
    have hh := Real.log_le_sub_one_of_pos hsp
    linarith
  have hlog : |4*d*Real.log (1+s)| ≤ 4*S*P := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*d*Real.log (1+s))]
    nlinarith
  have heq : Real.log gamma-(Real.log 2-2*d*Real.log (4*s))=
      (Real.log gamma-(Real.log 2-2*d*Real.log (4*s)+4*d*Real.log (1+s)))+
        4*d*Real.log (1+s) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add herr hlog).trans_eq (by ring))

/-- Graph node BG-CEPS, B2 exact exponent:
evaluating the leading lapse at v=K_e U^(d_e+2) gives the exact background
power -d(d_e+1), with an epsilon-dependent coefficient K_e^(-d).
In particular this does not substitute -d(d+1) for that power. -/
theorem bgCeps_curveExponent {U v K d de : ℝ}
    (hU : 0 < U) (hK : 0 < K) (hv : v=K*U^(de+2)) :
    2*4^(-2*d)*(Real.sqrt (v/U))^(-2*d)=
      (2*4^(-2*d)*K^(-d))*U^(-d*(de+1)) := by
  have hratio : v/U=K*U^(de+1) := by
    rw [hv,show de+2=(de+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
    field_simp
  rw [hratio,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : 0 ≤ K*U^(de+1)),
    show (1/2:ℝ)*(-2*d)= -d by ring,Real.mul_rpow hK.le (by positivity),
    ← Real.rpow_mul hU.le]
  rw [show (de+1)*(-d)= -d*(de+1) by ring]
  ring

/-- Graph node BG-CEPS, B2 multiplicative comparison: a uniformly bounded log error gives two-sided lapse comparison
with the same leading lapse. The exponential constants are selected before
the point or epsilon. -/
theorem bgCeps_lapseComparison {gamma gammaG E P : ℝ}
    (hg : 0 < gamma) (hgG : 0 < gammaG) (hE : 0 ≤ E)
    (hP : P ≤ 1) (herr : |Real.log gamma-Real.log gammaG| ≤ E*P) :
    Real.exp (-E)*gammaG ≤ gamma ∧ gamma ≤ Real.exp E*gammaG := by
  have hb : E*P ≤ E := by nlinarith
  have hlogs := abs_le.mp (herr.trans hb)
  have heq : Real.exp (Real.log gamma-Real.log gammaG)=gamma/gammaG := by
    rw [Real.exp_sub,Real.exp_log hg,Real.exp_log hgG]
  have hlow := Real.exp_le_exp.mpr hlogs.1
  have hupp := Real.exp_le_exp.mpr hlogs.2
  rw [heq] at hlow hupp
  exact ⟨(le_div_iff₀ hgG).mp hlow,(div_le_iff₀ hgG).mp hupp⟩

/-- Uniform coefficient step for Graph node BG-CEPS, B2
: an epsilon-uniform interval for K_e and the
bounded logarithmic error give one two-sided comparison constant, chosen
before d_e, U, K_e and gamma. The exponent remains -d(d_e+1). -/
theorem bgCeps_uniformLapsePower {d Klo Khi E : ℝ}
    (hd : 0 ≤ d) (hKlo : 0 < Klo) (hK : Klo ≤ Khi) (hE : 0 ≤ E) :
    ∃ M > 0, ∀ U de K gamma : ℝ, 0 < U → Klo ≤ K → K ≤ Khi → 0 < gamma →
      |Real.log gamma-Real.log ((2*4^(-2*d)*K^(-d))*U^(-d*(de+1)))| ≤ E →
      M⁻¹*U^(-d*(de+1)) ≤ gamma ∧ gamma ≤ M*U^(-d*(de+1)) := by
  let A := 2*(4:ℝ)^(-2*d)
  let lo := Real.exp (-E)*A*Khi^(-d)
  let hi := Real.exp E*A*Klo^(-d)
  have hKhi : 0 < Khi := hKlo.trans_le hK
  have hA : 0 < A := by dsimp [A]; positivity
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : 0 < hi := by dsimp [hi]; positivity
  let M := max 1 (max hi lo⁻¹)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_left _ _)
  have hhiM : hi ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hloM : lo⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMlo : M⁻¹ ≤ lo := by
    have hh := (inv_le_inv₀ hM (inv_pos.mpr hlo)).mpr hloM
    simpa only [inv_inv] using hh
  refine ⟨M,hM,?_⟩
  intro U de K gamma hU hK1 hK2 hgamma herr
  have hKp : 0 < K := hKlo.trans_le hK1
  have hlK : Khi^(-d) ≤ K^(-d) := Real.rpow_le_rpow_of_nonpos hKp hK2 (by linarith)
  have huK : K^(-d) ≤ Klo^(-d) := Real.rpow_le_rpow_of_nonpos hKlo hK1 (by linarith)
  have hG : 0 < (A*K^(-d))*U^(-d*(de+1)) := by positivity
  have hgBounds := bgCeps_lapseComparison hgamma hG hE (P := 1) le_rfl (by simpa [A] using herr)
  have hPow : 0 ≤ U^(-d*(de+1)) := by positivity
  constructor
  · calc
      _ ≤ lo*U^(-d*(de+1)) := mul_le_mul_of_nonneg_right hMlo hPow
      _ ≤ Real.exp (-E)*((A*K^(-d))*U^(-d*(de+1))) := by
        have hh := mul_le_mul_of_nonneg_left hlK (show 0 ≤ Real.exp (-E)*A*U^(-d*(de+1)) by positivity)
        dsimp only [lo]
        nlinarith only [hh]
      _ ≤ gamma := hgBounds.1
  · calc
      gamma ≤ Real.exp E*((A*K^(-d))*U^(-d*(de+1))) := hgBounds.2
      _ ≤ hi*U^(-d*(de+1)) := by
        have hh := mul_le_mul_of_nonneg_left huK (show 0 ≤ Real.exp E*A*U^(-d*(de+1)) by positivity)
        dsimp only [hi]
        nlinarith only [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hhiM hPow

end CriticalCollapse.MiscBGA
