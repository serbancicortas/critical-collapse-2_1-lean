module

public import CriticalCollapse.Proofs.Mgapp295.GammaScaling
public import CriticalCollapse.Proofs.Mgapp295.GammaLimit

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology CextO

/-- Graph node MG-APP-MASS#constant-estimate, numerical background product
: the two source relative errors at most 1/100
and c²<1 give the strict-room bound 3.1 for |Lambda|R² gamma.
The square in the radius error is retained exactly. -/
theorem mgAppMass_background_product {Λ c u R g er eg : ℝ}
    (hΛ : Λ < 0) (hc : c^2 < 1) (hu : 0 < |u|)
    (hR : R = |u|/2 * (1+er))
    (hg : g = (4*(c^2+2)/|Λ|) * |u|^(-2 : ℝ) * (1+eg))
    (her : |er| ≤ 1/100) (heg : |eg| ≤ 1/100) :
    |Λ| * R^2 * g = (c^2+2)*(1+er)^2*(1+eg) ∧ |Λ| * R^2 * g ≤ 31/10 := by
  have hΛ0 : |Λ| ≠ 0 := (abs_pos.mpr hΛ.ne).ne'
  have hu0 : u ≠ 0 := (abs_pos.mp hu)
  have heq : |Λ| * R^2 * g = (c^2+2)*(1+er)^2*(1+eg) := by
    rw [hR,hg,Real.rpow_neg hu.le,Real.rpow_two]
    field_simp [hΛ0,hu0]
    ring
  refine ⟨heq,?_⟩
  rw [heq]
  have her' := abs_le.mp her
  have heg' := abs_le.mp heg
  have hr0 : 0 ≤ 1+er := by linarith only [her'.1]
  have hg0 : 0 ≤ 1+eg := by linarith only [heg'.1]
  have hr2 : (1+er)^2 ≤ (101/100 : ℝ)^2 := by nlinarith only [her'.2,hr0]
  have hc0 : 0 ≤ c^2+2 := by positivity
  calc
    (c^2+2)*(1+er)^2*(1+eg) ≤ 3*(101/100 : ℝ)^2*(101/100) := by
      gcongr
      · linarith only [hc]
      · linarith only [heg'.2]
    _ ≤ 31/10 := by norm_num

/-- Graph node MG-APP-MASS#constant-estimate:
the actual forward datum's gamma product follows from the two exact
source relative-error expansions and the epsilon-factor bound. -/
theorem mgAppMass_constant_estimate_of_inputs {Λ V0 ε er eg : ℝ} {n : ℕ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (B0_IN51 : forwardRadius rbg V0 ε = |Elem.uEps ε|/2 * (1+er))
    (P_future_noncollapsing_gamma_background_exterior :
      Elem.dataGamma (forwardRadius rbg V0 ε)
        (fun x => φbg (Elem.uEps ε,forwardAreaInverse n rbg V0 ε x))
        (forwardRadius rbg V0 ε) =
          (4*(Elem.b0c n^2+2)/|Λ|) * |Elem.uEps ε|^(-2 : ℝ) * (1+eg))
    (her : |er| ≤ 1/100) (heg : |eg| ≤ 1/100)
    (hfactor : (2 : ℝ)^(ε*(2-ε)) *
      (Elem.dataGamma (forwardRadius rbg V0 ε)
        (fun x => φbg (Elem.uEps ε,forwardAreaInverse n rbg V0 ε x))
        (forwardRadius rbg V0 ε))^(-ε*(2-ε)) ≤ 129/1600) :
    let g := Elem.dataGamma (forwardRadius rbg V0 ε)
      (fun x => φbg (Elem.uEps ε,forwardAreaInverse n rbg V0 ε x))
      (forwardRadius rbg V0 ε)
    |Λ| * (forwardRadius rbg V0 ε)^2 * g ≤ 31/10 ∧
    |Λ| * (forwardRadius rbg V0 ε)^2 *
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) =
      (|Λ| * (forwardRadius rbg V0 ε)^2 * g) *
        ((2 : ℝ)^(ε*(2-ε))*g^(-ε*(2-ε))) ∧
    |Λ| * (forwardRadius rbg V0 ε)^2 *
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) ≤ 1/4 := by
  dsimp only
  let g := Elem.dataGamma (forwardRadius rbg V0 ε)
    (fun x => φbg (Elem.uEps ε,forwardAreaInverse n rbg V0 ε x))
    (forwardRadius rbg V0 ε)
  have hu : 0 < |Elem.uEps ε| := by rw [Elem.abs_uEps]; positivity
  have hbg := (mgAppMass_background_product hΛ (Elem.b0Par_c_sq_mem n hn).1.2 hu
    B0_IN51 P_future_noncollapsing_gamma_background_exterior her heg).2
  have hg : 0 < g := mul_pos (by norm_num) (Elem.dataOmega2_pos _ _ _)
  have hprod : |Λ| * (forwardRadius rbg V0 ε)^2 *
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) =
      (|Λ| * (forwardRadius rbg V0 ε)^2 * g) *
        ((2 : ℝ)^(ε*(2-ε))*g^(-ε*(2-ε))) := by
    rw [mgApp_forwardDatum_gamma]
    change |Λ| * (forwardRadius rbg V0 ε)^2 * ((2 : ℝ)^(ε*(2-ε))*g^((1-ε)^2)) = _
    rw [show (1-ε)^2 = 1 + (-ε*(2-ε)) by ring,Real.rpow_add hg,Real.rpow_one]
    ring
  refine ⟨hbg,hprod,?_⟩
  rw [hprod]
  calc
    _ ≤ (31/10 : ℝ)*(129/1600) := mul_le_mul hbg hfactor (by positivity) (by norm_num)
    _ ≤ 1/4 := by norm_num

end CriticalCollapse.Mgapp295
