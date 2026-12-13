module

public import CriticalCollapse.Proofs.BnChainA.PhysicalMassExpansion
public import CriticalCollapse.Proofs.EpsChainA.Mass

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-03: substitute the
complete mass-computation predecessor's formula into the normalized
expression. This uses its actual mass value and does not introduce a
new spacetime field or a mass-error hypothesis. -/
theorem bn03_mass_predecessor_normalization
    {a Λ ε γ g d e R m : ℝ} (ha : 0 ≤ a) (hΛ : Λ < 0)
    (hε : 0 < ε) (hγ : 0 < γ)
    (hbackground : γ=(4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)*(1+g))
    (hr : R=|Elem.uEps ε| *(1/2+d))
    (hm : m=((-2+e)/γ)*(2:ℝ)^(-ε*(2-ε))*γ^(ε*(2-ε))-Λ*R^2+1) :
    m-1=|Λ| * |Elem.uEps ε|^2*bn03NormalizedMass a Λ (ε,g,d,e) := by
  let γε := (2:ℝ)^(ε*(2-ε))*γ^((1-ε)^2)
  have hγε : 0 < γε := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hγ _)
  have hlog : Real.log γε=(1-ε)^2*Real.log γ+ε*(2-ε)*Real.log 2 := by
    dsimp only [γε]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne'
      (Real.rpow_pos_of_pos hγ _).ne',Real.log_rpow (by norm_num : (0:ℝ)<2),
      Real.log_rpow hγ]
    ring
  have hi := bn03_inverse_gamma_normalization
    (div_pos (mul_pos (by norm_num) (by linarith : 0<a+2)) (abs_pos.mpr hΛ.ne))
    hγ hγε hε hbackground hlog
  have hs := EpsChainA.inverseGammaScaling hγ hγε hlog
  have hm' : m-1=(-2+e)*γε⁻¹+|Λ| *R^2 := by
    rw [hm,hs,abs_of_neg hΛ]
    ring
  rw [hm',hi,hr,bn03NormalizedMass]
  dsimp only
  field_simp
  ring

/-- Graph node BN-03, quantitative
assembly from the full mass-computation formula and separate background
rows. All constants and the single remainder precede epsilon and V. -/
theorem bn03_mass_predecessor_expansion
    {a Λ δ Cγ Cr Cm : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hΛ : Λ < 0) (hδ : 0 < δ) (hCγ : 0 ≤ Cγ) (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    {S : Set ℝ} {γ R m : ℝ → ℝ → ℝ}
    (hpositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, 0 < γ ε V)
    (hgamma : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ))-1| ≤ Cγ*|Elem.uEps ε|^δ)
    (hradius : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |R ε V-|Elem.uEps ε|/2| ≤ Cr*|Elem.uEps ε|^(a+2))
    (hmass : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ e : ℝ → ℝ, ∀ V ∈ S,
      |e V| ≤ Cm*|Elem.uEps ε|^(a+1) ∧
      m ε V=((-2+e V)/γ ε V)*(2:ℝ)^(-ε*(2-ε))*(γ ε V)^(ε*(2-ε))-
        Λ*(R ε V)^2+1) :
    ∃ E : ℝ → ℝ → ℝ, ∃ C > 0,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, |E ε V| ≤ C*ε) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
        m ε V-1=|Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+E ε V)) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, m ε V<1) := by
  classical
  let e := fun ε => if h : ∃ e : ℝ → ℝ, ∀ V ∈ S,
      |e V| ≤ Cm*|Elem.uEps ε|^(a+1) ∧
      m ε V=((-2+e V)/γ ε V)*(2:ℝ)^(-ε*(2-ε))*(γ ε V)^(ε*(2-ε))-
        Λ*(R ε V)^2+1 then h.choose else fun _ => 0
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |e ε V| ≤ Cm*|Elem.uEps ε|^(a+1) ∧
      m ε V=((-2+e ε V)/γ ε V)*(2:ℝ)^(-ε*(2-ε))*(γ ε V)^(ε*(2-ε))-
        Λ*(R ε V)^2+1 := by
    filter_upwards [hmass] with ε h
    simpa only [e,dite_eq_left h] using h.choose_spec
  let g := fun ε V => γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ))-1
  let d := fun ε V => R ε V/|Elem.uEps ε|-1/2
  let M := max Cγ (max Cr Cm)
  have herrors : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      |g ε V| ≤ M*ε ∧ |d ε V| ≤ M*ε ∧ |e ε V| ≤ M*ε := by
    filter_upwards [hgamma,hradius,he,Elem.bn01_rpow_le_eps hδ,
      Elem.bn01_rpow_le_eps (show 0<a+1 by linarith),self_mem_nhdsWithin]
      with ε hg hr he hδe hae hε V hV
    have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
    have hd := bn03_relative_radius_error hU (hr V hV)
    refine ⟨?_,?_,?_⟩
    · exact ((hg V hV).trans (mul_le_mul_of_nonneg_left hδe hCγ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
    · exact (hd.trans (mul_le_mul_of_nonneg_left hae hCr)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.le)
    · exact ((he V hV).1.trans (mul_le_mul_of_nonneg_left hae hCm)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le)
  obtain ⟨K,hK,hbound⟩ := bn03_normalized_mass_error (a := a) (Λ := Λ) herrors
  let E := fun ε V => bn03NormalizedMass a Λ (ε,g ε V,d ε V,e ε V)-(-8/(a+2)+1/4)
  have hidentity : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      m ε V-1=|Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+E ε V) := by
    filter_upwards [hpositive,he,self_mem_nhdsWithin] with ε hp he hε V hV
    have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
    have hb : 0<(4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ) :=
      mul_pos (div_pos (mul_pos (by norm_num) (by linarith : 0<a+2))
        (abs_pos.mpr hΛ.ne)) (Real.rpow_pos_of_pos hU _)
    have hg : γ ε V=(4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)*(1+g ε V) := by
      dsimp only [g]
      rw [show 1+(γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ))-1)=
        γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)) by ring]
      field_simp [hb.ne',abs_ne_zero.mpr hΛ.ne]
    have hd : R ε V=|Elem.uEps ε| *(1/2+d ε V) := by
      dsimp only [d]
      field_simp
      ring
    have hh := bn03_mass_predecessor_normalization ha hΛ hε (hp V hV) hg hd (he V hV).2
    convert hh using 1
    dsimp only [E]
    ring
  have herror : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, |E ε V| ≤ K*ε := hbound
  refine ⟨E,max 1 K,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_,hidentity,
    bn03_uniform_mass_sign ha ha1 hΛ herror hidentity⟩
  filter_upwards [herror,self_mem_nhdsWithin] with ε hh hε V hV
  exact (hh V hV).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)

end CriticalCollapse.BnChainA
