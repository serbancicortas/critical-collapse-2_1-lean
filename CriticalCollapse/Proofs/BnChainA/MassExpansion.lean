module

public import CriticalCollapse.Proofs.BnChainA.MassMonotonicity
public import CriticalCollapse.Proofs.NcAsym.Core

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Asymptotics

/-- The normalized mass expression obtained by substituting the source
cone formulas at TeX L.2357–2362. The four arguments are epsilon,
the relative gamma error, the radius error after division by |u_epsilon|,
and the error in four times the incoming radius derivative. -/
noncomputable def bn03NormalizedMass (a Λ : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (-2+x.2.2.2)*(4/(a+2))*Real.exp
    (x.1*(2-x.1)*(Real.log (4*(a+2)/|Λ|)-Real.log 2)-2*x.1*Real.log 2-
      (1-x.1)^2*Real.log (1+x.2.1))+(1/2+x.2.2.1)^2

/-- Graph node BN-03, the source leading coefficient (TeX L.2362):
the normalized expression at zero error is exactly the printed coefficient. -/
theorem bn03_normalized_mass_zero (a Λ : ℝ) :
    bn03NormalizedMass a Λ 0 = -8/(a+2)+1/4 := by
  simp only [bn03NormalizedMass,Prod.fst_zero,Prod.snd_zero,add_zero,mul_zero,
    zero_mul,sub_zero,Real.log_one,Real.exp_zero,mul_one]
  ring

/-- Graph node BN-03, uniform error mechanism (TeX L.2360–2362):
a differentiable normalized expression sends uniformly O(epsilon)
source errors to a uniformly O(epsilon) mass error. Constants precede
all epsilon and point quantifiers. -/
theorem bn03_uniform_linear_error {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : DifferentiableAt ℝ f 0)
    {T : Type*} {S : Set T} {x : ℝ → T → E} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, ‖x ε V‖ ≤ C*ε) :
    ∃ K ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, |f (x ε V)-f 0| ≤ K*ε := by
  obtain ⟨K,hK,hbound⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  have ht : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => C*ε) := by fun_prop
    simpa using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsmall := ht.eventually (eventually_lt_nhds hδ)
  refine ⟨K*C,mul_nonneg hK.le hC,?_⟩
  filter_upwards [hx,hsmall] with ε hε hsmall V hV
  have hnorm : ‖x ε V‖ < δ := (hε V hV).trans_lt hsmall
  have hh := hball (by simpa only [dist_zero_right] using hnorm)
  simp only [sub_zero,Real.norm_eq_abs] at hh
  exact hh.trans (by nlinarith [hε V hV])

/-- Graph node BN-03, the quantitative O(epsilon) calculation
(TeX L.2357–2362). Every source error is retained separately;
the conclusion is uniform over the entire exterior cone interval.
This calculation does not assume a mass remainder or its bound. -/
theorem bn03_normalized_mass_error {a Λ C : ℝ}
    {S : Set ℝ} {g d e : ℝ → ℝ → ℝ}
    (hsource : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |g ε V| ≤ C*ε ∧ |d ε V| ≤ C*ε ∧ |e ε V| ≤ C*ε) :
    ∃ K ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |bn03NormalizedMass a Λ (ε,g ε V,d ε V,e ε V)-(-8/(a+2)+1/4)| ≤ K*ε := by
  have hd : DifferentiableAt ℝ (bn03NormalizedMass a Λ) 0 := by
    unfold bn03NormalizedMass
    fun_prop (disch := norm_num)
  have hx : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      ‖(ε,g ε V,d ε V,e ε V)‖ ≤ (max 1 C)*ε := by
    filter_upwards [hsource,self_mem_nhdsWithin] with ε hε hε0 V hV
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hε0,max_le_iff]
    have hc := mul_le_mul_of_nonneg_right (le_max_right 1 C) hε0.le
    exact ⟨by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) hε0.le,
      (hε V hV).1.trans hc,(hε V hV).2.1.trans hc,(hε V hV).2.2.trans hc⟩
  obtain ⟨K,hK,hbound⟩ := bn03_uniform_linear_error hd
    (show 0 ≤ max 1 C from le_trans (by norm_num) (le_max_left _ _)) hx
  refine ⟨K,hK,?_⟩
  simpa only [bn03_normalized_mass_zero] using hbound

/-- Graph node BN-03, exact renormalization of the actual perturbed
gamma (TeX L.2357–2362). The logarithmic BN-02 identity and the full
relative background error produce the factor sixteen; it is not added
as a limiting assumption. -/
theorem bn03_inverse_gamma_normalization {K γ γε ε g : ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hγε : 0 < γε) (hε : 0 < ε)
    (hbackground : γ=K*|Elem.uEps ε|^(-2:ℝ)*(1+g))
    (hlog : Real.log γε=(1-ε)^2*Real.log γ+ε*(2-ε)*Real.log 2) :
    γε⁻¹=|Elem.uEps ε|^2*(16/K)*Real.exp
      (ε*(2-ε)*(Real.log K-Real.log 2)-2*ε*Real.log 2-
        (1-ε)^2*Real.log (1+g)) := by
  let U := |Elem.uEps ε|
  have hU : 0 < U := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hp : 0 < K*U^(-2:ℝ) := mul_pos hK (Real.rpow_pos_of_pos hU _)
  have hg : 0 < 1+g := pos_of_mul_pos_right (hbackground ▸ hγ) hp.le
  have hlogU : Real.log U = -(Real.log 2)/ε := by
    dsimp [U]
    rw [Elem.abs_uEps,Real.log_rpow (by norm_num : (0:ℝ)<2)]
    ring
  have hlogγ : Real.log γ=Real.log K-2*Real.log U+Real.log (1+g) := by
    rw [hbackground,Real.log_mul hp.ne' hg.ne',
      Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU]
    ring
  have h16 : Real.log (16:ℝ)=4*Real.log 2 := by
    rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
    norm_num
  have he : -Real.log γε = Real.log (U^2)+Real.log (16/K)+
      (ε*(2-ε)*(Real.log K-Real.log 2)-2*ε*Real.log 2-
        (1-ε)^2*Real.log (1+g)) := by
    rw [hlog,hlogγ,Real.log_pow,Real.log_div (by norm_num : (16:ℝ) ≠ 0) hK.ne',h16,hlogU]
    field_simp
    ring
  calc
    γε⁻¹ = Real.exp (-Real.log γε) := by
      rw [Real.exp_neg,Real.exp_log hγε]
    _ = U^2*(16/K)*Real.exp
        (ε*(2-ε)*(Real.log K-Real.log 2)-2*ε*Real.log 2-
          (1-ε)^2*Real.log (1+g)) := by
      rw [he,Real.exp_add,Real.exp_add,Real.exp_log (sq_pos_of_pos hU),
        Real.exp_log (div_pos (by norm_num) hK)]

/-- Graph node BN-03, physical mass identity (TeX L.2357–2362).
The mass is the frozen Hawking mass of the original fields, with the
same-domain incoming/outgoing derivatives. The normalized expression
is derived from the gamma and radius source formulas. -/
theorem bn03_physical_mass_normalization
    {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {a Λ ε γ g d e : ℝ} (ha : 0 ≤ a) (hΛ : Λ < 0) (hε : 0 < ε)
    (hΩ : 0 < Ω p) (hv : 0 < partialV D r p) (hγ : 0 < γ)
    (hbackground : γ=(4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)*(1+g))
    (hlog : Real.log (Ω p/partialV D r p)=
      (1-ε)^2*Real.log γ+ε*(2-ε)*Real.log 2)
    (hr : r p=|Elem.uEps ε| * (1/2+d))
    (hu : 4*partialU D r p=-2+e) :
    hawkingMass Λ D Ω r p-1=|Λ| * |Elem.uEps ε|^2*
      bn03NormalizedMass a Λ (ε,g,d,e) := by
  have hΛa : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have ha2 : 0 < a+2 := by linarith
  have hinv := bn03_inverse_gamma_normalization
    (div_pos (mul_pos (by norm_num) ha2) hΛa) hγ (div_pos hΩ hv) hε hbackground hlog
  have hratio : (Ω p/partialV D r p)⁻¹=(Ω p)⁻¹*partialV D r p := by
    rw [inv_div,mul_comm,div_eq_mul_inv]
  rw [hratio] at hinv
  have hm : hawkingMass Λ D Ω r p-1=
      (4*partialU D r p)*((Ω p)⁻¹*partialV D r p)+|Λ| * (r p)^2 := by
    rw [hawkingMass,abs_of_neg hΛ]
    ring
  rw [hm,hu,hinv,hr,bn03NormalizedMass]
  dsimp only
  field_simp
  ring

end CriticalCollapse.BnChainA
