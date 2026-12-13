module

public import CriticalCollapse.Proofs.Mgapp295.GammaScaling
public import CriticalCollapse.Proofs.Mgapp295.GammaLimit
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 Elem CextO

/-- Graph node MG-APP-MASS#gamma-asymptotics:
the exact scaling law for the actual area datum at every radius, with the
unperturbed gamma still explicitly the model data gamma. Identifying that
gamma with the physical background quotient is a separate gauge obligation. -/
theorem mgAppMass_gammaModel (n : ℕ) (r φ : ℝ × ℝ → ℝ) (V0 ε ρ : ℝ) :
    Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) ρ =
      (2 : ℝ) ^ (ε * (2 - ε)) *
        (Elem.dataGamma (forwardRadius r V0 ε)
          (fun x => φ (uEps ε,forwardAreaInverse n r V0 ε x)) ρ) ^ ((1-ε)^2) :=
  Mgapp295.mgApp_forwardDatum_gamma n r φ V0 ε ρ

/-- Graph node MG-APP-MASS#gamma-asymptotics:
the exact exponential identity and its zero limit, using the graph's fixed
positive exponent 2-alpha_n. -/
theorem mgAppMass_gammaDecay (n : ℕ) (hn : 4 ≤ n) :
    (∀ ε > 0, |uEps ε| ^ (2-b0alpha n) =
      Real.exp (-((2-b0alpha n)*Real.log 4)/(2*ε))) ∧
    Tendsto (fun ε : ℝ => |uEps ε| ^ (2-b0alpha n)) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  refine ⟨?_,?_⟩
  · intro ε hε
    rw [bn01_abs_rpow,Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),hlog]
    congr 1
    field_simp
  · have hu : Tendsto (fun ε : ℝ => |uEps ε|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [abs_zero] using (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
    have hβ := (b0Par_two_sub_alpha n hn).2.1
    simpa only [Real.zero_rpow hβ.ne'] using hu.rpow_const (Or.inr hβ.le)

/-- Graph node MG-APP-MASS#gamma-asymptotics:
the FULL physical gamma-background-exterior conclusion, including BOTH
expansions on every exterior slice, gives the endpoint smallness with the
same fixed source constant. No model/physical gamma identification is assumed
or hidden in this analytic component. -/
theorem mgAppMass_gammaPhysical_small_of_inputs {n : ℕ} {Λ uIn V0 C : ℝ}
    (hn : 4 ≤ n) (huIn : uIn < 0) (hV0 : 0 ≤ V0)
    (Γ e0 e1 : ℝ × ℝ → ℝ)
    (hGammaBackgroundExterior : ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      Γ (u,V) = Γ (u,0) * (1+e0 (u,V)) ∧
      |e0 (u,V)| ≤ C * V * |u| ^ (b0c n^2+1) ∧
      Γ (u,V) = (4*(b0c n^2+2)/|Λ|) * |u|^(-2 : ℝ) * (1+e1 (u,V)) ∧
      |e1 (u,V)| ≤ C * |u| ^ (2-b0alpha n)) :
    Tendsto (fun ε : ℝ => e1 (uEps ε,V0)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Γ (uEps ε,V0) = (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2 : ℝ) *
        (1+e1 (uEps ε,V0)) ∧
      |e1 (uEps ε,V0)| ≤ C * |uEps ε| ^ (2-b0alpha n) ∧
      |e1 (uEps ε,V0)| ≤ 1/100 ∧
      C * |uEps ε| ^ (2-b0alpha n) ≤ 1/100 := by
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 :=
    (bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn)).mono (fun _ h => ⟨h.1.le,h.2⟩)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |e1 (uEps ε,V0)| ≤ C * |uEps ε| ^ (2-b0alpha n) :=
    hin.mono (fun ε hε => (hGammaBackgroundExterior _ hε V0 ⟨hV0,le_rfl⟩).2.2.2)
  have he := Mgapp295.mgApp_error_tendsto_zero (b0Par_two_sub_alpha n hn).2.1
    (fun ε => e1 (uEps ε,V0)) hbound
  have hsmall := (mgAppMass_gammaDecay n hn).2.const_mul C
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * |uEps ε| ^ (2-b0alpha n) ≤ 1/100 := by
    have hh : Tendsto (fun ε : ℝ => C * |uEps ε| ^ (2-b0alpha n)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hsmall
    exact (hh.eventually (eventually_lt_nhds (show (0 : ℝ)<1/100 by norm_num))).mono (fun _ h => h.le)
  refine ⟨he,?_⟩
  filter_upwards [hin,hs] with ε hε hsε
  have hh := hGammaBackgroundExterior _ hε V0 ⟨hV0,le_rfl⟩
  exact ⟨hh.2.2.1,hh.2.2.2,hh.2.2.2.trans hsε,hsε⟩

end CriticalCollapse.MgEndA
