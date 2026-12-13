module

public import CriticalCollapse.Proofs.Mgapp295.ConstantEstimate

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology CextO

/-- Graph node MG-APP-MASS#constant-estimate, eventual source conclusion
: the actual physical background gamma and radius
asymptotics give the factor limit 1/16, the background product bound 3.1,
the exact perturbed product decomposition, and the final bound 1/4.
No small-error or epsilon-factor estimate is added as a premise. -/
theorem mgAppMass_constant_eventually_of_inputs {n : ℕ} {Λ V0 C Cr : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (g er eg : ℝ → ℝ)
    (B0_IN51 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      forwardRadius rbg V0 ε = |Elem.uEps ε|/2 * (1+er ε) ∧
      |er ε| ≤ Cr * |Elem.uEps ε|^(Elem.b0c n^2+1))
    (P_future_noncollapsing_gamma_background_exterior : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      g ε = (4*(Elem.b0c n^2+2)/|Λ|) * |Elem.uEps ε|^(-2 : ℝ) * (1+eg ε) ∧
      |eg ε| ≤ C * |Elem.uEps ε|^(2-Elem.b0alpha n))
    (MG_APP_MASS_gamma_asymptotics : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) = (2 : ℝ)^(ε*(2-ε))*(g ε)^((1-ε)^2)) :
    Tendsto (fun ε : ℝ => (2 : ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)))
      (𝓝[>] 0) (𝓝 (1/16 : ℝ)) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Λ| * (forwardRadius rbg V0 ε)^2 * g ε =
        (Elem.b0c n^2+2)*(1+er ε)^2*(1+eg ε) ∧
      |Λ| * (forwardRadius rbg V0 ε)^2 * g ε ≤ 31/10 ∧
      |Λ| * (forwardRadius rbg V0 ε)^2 *
        Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
          (forwardRadius rbg V0 ε) =
        (|Λ| * (forwardRadius rbg V0 ε)^2 * g ε) *
          ((2 : ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε))) ∧
      |Λ| * (forwardRadius rbg V0 ε)^2 *
        Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
          (forwardRadius rbg V0 ε) ≤ 1/4 := by
  have hβ := (Elem.b0Par_two_sub_alpha n hn).2.1
  have hb : 0 < Elem.b0c n^2+1 := by positivity
  have hA : 0 < 4*(Elem.b0c n^2+2)/|Λ| := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  have her := mgApp_error_tendsto_zero hb er (B0_IN51.mono (fun _ h => h.2))
  have heg := mgApp_error_tendsto_zero hβ eg
    (P_future_noncollapsing_gamma_background_exterior.mono (fun _ h => h.2))
  have hflim : Tendsto (fun ε : ℝ => (2 : ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)))
      (𝓝[>] 0) (𝓝 (1/16 : ℝ)) := by
    apply (mgApp_gamma_factor_limit hA eg heg).congr'
    filter_upwards [P_future_noncollapsing_gamma_background_exterior] with ε hε
    rw [hε.1]
  have hf := hflim.eventually (eventually_lt_nhds (show (1/16 : ℝ)<129/1600 by norm_num))
  have heR : ∀ᶠ ε : ℝ in 𝓝[>] 0, |er ε| < 1/100 := by
    have hh : Tendsto (fun ε => |er ε|) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using her.abs
    exact hh.eventually (eventually_lt_nhds (show (0 : ℝ)<1/100 by norm_num))
  have heG : ∀ᶠ ε : ℝ in 𝓝[>] 0, |eg ε| < 1/100 := by
    have hh : Tendsto (fun ε => |eg ε|) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using heg.abs
    exact hh.eventually (eventually_lt_nhds (show (0 : ℝ)<1/100 by norm_num))
  refine ⟨hflim,?_⟩
  filter_upwards [B0_IN51,P_future_noncollapsing_gamma_background_exterior,
    MG_APP_MASS_gamma_asymptotics,heR,heG,hf] with ε hR hG hscale hEr hEg hfactor
  have hu : 0 < |Elem.uEps ε| := by rw [Elem.abs_uEps]; positivity
  have hbg := mgAppMass_background_product hΛ (Elem.b0Par_c_sq_mem n hn).1.2 hu
    hR.1 hG.1 hEr.le hEg.le
  have h1eg : 0 < 1+eg ε := by have := (abs_lt.mp hEg).1; linarith only [this]
  have hg : 0 < g ε := by rw [hG.1]; positivity
  have hprod : |Λ| * (forwardRadius rbg V0 ε)^2 *
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) =
      (|Λ| * (forwardRadius rbg V0 ε)^2 * g ε) *
        ((2 : ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε))) := by
    rw [hscale,show (1-ε)^2 = 1+(-ε*(2-ε)) by ring,Real.rpow_add hg,Real.rpow_one]
    ring
  refine ⟨hbg.1,hbg.2,hprod,?_⟩
  rw [hprod]
  calc
    _ ≤ (31/10 : ℝ)*(129/1600) := mul_le_mul hbg.2 hfactor.le (by positivity) (by norm_num)
    _ ≤ 1/4 := by norm_num

/-- Graph node MG-APP-MASS#constant-estimate, exact power decomposition
: expand the negative epsilon power of the
physical gamma asymptotic, including both explicit u-epsilon factors. -/
theorem mgAppMass_gamma_power_decomposition {A ε g e : ℝ}
    (hA : 0 < A) (he : 0 < 1+e)
    (hg : g = A * |Elem.uEps ε|^(-2 : ℝ) * (1+e)) :
    g^(-ε*(2-ε)) = |Elem.uEps ε|^(4*ε) * |Elem.uEps ε|^(-2*ε^2) *
      A^(-ε*(2-ε)) * (1+e)^(-ε*(2-ε)) := by
  have hu : 0 < |Elem.uEps ε| := by rw [Elem.abs_uEps]; positivity
  rw [hg,Real.mul_rpow (by positivity : 0 ≤ A * |Elem.uEps ε|^(-2 : ℝ)) he.le,
    Real.mul_rpow hA.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le,
    show (-2 : ℝ)*(-ε*(2-ε)) = 4*ε + (-2*ε^2) by ring,Real.rpow_add hu]
  ring

end CriticalCollapse.Mgapp295
