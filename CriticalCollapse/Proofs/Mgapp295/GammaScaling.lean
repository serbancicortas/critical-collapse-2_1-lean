module

public import CriticalCollapse.Proofs.Elem.DataMass
public import CriticalCollapse.Proofs.CextO.Forward
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set MeasureTheory

/-- Graph node MG-APP-MASS#gamma-asymptotics, source scaling formula
(arXiv v1 L.2401): the actual model data gamma for
lambda times a datum is 2^(1-lambda^2) gamma^lambda^2. The derivative
is within the original closed radius interval, including its endpoints. -/
theorem mgApp_dataGamma_scale (R k : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    Elem.dataGamma R (fun x => k*f x) ρ =
      (2:ℝ)^(1-k^2)*(Elem.dataGamma R f ρ)^(k^2) := by
  have he : (fun s => s*(derivWithin (fun x => k*f x) (Icc 0 R) s)^2) =
      fun s => k^2*(s*(derivWithin f (Icc 0 R) s)^2) := by
    funext s
    rw [derivWithin_const_mul_field]
    ring
  dsimp only [Elem.dataGamma,Elem.dataOmega2]
  rw [he,intervalIntegral.integral_const_mul,Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
    ← Real.exp_mul]
  rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),sub_add_cancel,Real.rpow_one]
  congr 1
  ring

/-- Graph node MG-APP-MASS#gamma-asymptotics:
the exact epsilon form of the source model-gamma identity. -/
theorem mgApp_dataGamma_epsilon (R ε : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    Elem.dataGamma R (fun x => (1-ε)*f x) ρ =
      (2:ℝ)^(ε*(2-ε))*(Elem.dataGamma R f ρ)^((1-ε)^2) := by
  rw [mgApp_dataGamma_scale,show 1-(1-ε)^2=ε*(2-ε) by ring]

/-- Graph node MG-APP-MASS#gamma-asymptotics, actual datum
(845): the concrete forward datum satisfies the
source epsilon gamma law with its unperturbed area-radius trace. -/
theorem mgApp_forwardDatum_gamma (n : ℕ) (rbg φbg : ℝ × ℝ → ℝ) (V0 ε ρ : ℝ) :
    Elem.dataGamma (CextO.forwardRadius rbg V0 ε) (CextO.forwardDatum n rbg φbg V0 ε) ρ =
      (2:ℝ)^(ε*(2-ε))*
        (Elem.dataGamma (CextO.forwardRadius rbg V0 ε)
          (fun x => φbg (Elem.uEps ε,CextO.forwardAreaInverse n rbg V0 ε x)) ρ)^((1-ε)^2) := by
  exact mgApp_dataGamma_epsilon (CextO.forwardRadius rbg V0 ε) ε
    (fun x => φbg (Elem.uEps ε,CextO.forwardAreaInverse n rbg V0 ε x)) ρ

end CriticalCollapse.Mgapp295
