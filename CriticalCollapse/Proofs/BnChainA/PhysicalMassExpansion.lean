module

public import CriticalCollapse.Proofs.BnChainA.MassExpansion

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-03, normalization of the actual radius error
(TeX L.2360–2362): division by the cutoff radius loses precisely one
power, so the source radius error is still little-o of epsilon. -/
theorem bn03_relative_radius_error {U R C a : ℝ} (hU : 0 < U)
    (hr : |R-U/2| ≤ C*U^(a+2)) :
    |R/U-1/2| ≤ C*U^(a+1) := by
  have he : R/U-1/2=(R-U/2)/U := by field_simp
  rw [he,abs_div,abs_of_pos hU]
  have hp : U^(a+2)=U^(a+1)*U := by
    rw [show a+2=(a+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
  apply (div_le_iff₀ hU).mpr
  simpa only [hp,mul_assoc] using hr

/-- Graph node BN-03, uniform physical exterior-cone expansion
(TeX L.2357–2362). The supplied rows concern the original gamma,
radius and incoming radius derivative. The physical mass remainder is
constructed, bounded by C epsilon and proved strictly negative on the
whole closed exterior interval. This analytic implication still needs
the complete graph computation predecessors on the actual data. -/
theorem bn03_physical_exterior_expansion
    {a Λ δ Cγ Cr Cu : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hΛ : Λ < 0) (hδ : 0 < δ) (hCγ : 0 ≤ Cγ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    {V0 : ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Ω r : ℝ → ℝ × ℝ → ℝ} {γ : ℝ → ℝ → ℝ}
    (hpositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      0 < Ω ε (Elem.uEps ε,V) ∧ 0 < partialV (D ε) (r ε) (Elem.uEps ε,V) ∧
      0 < γ ε V)
    (hgamma : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      |γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ))-1| ≤ Cγ*|Elem.uEps ε|^δ)
    (hradius : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      |r ε (Elem.uEps ε,V)-|Elem.uEps ε|/2| ≤ Cr*|Elem.uEps ε|^(a+2))
    (hincoming : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      |partialU (D ε) (r ε) (Elem.uEps ε,V)+1/2| ≤ Cu*|Elem.uEps ε|^(a+1))
    (hlog : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      Real.log (Ω ε (Elem.uEps ε,V)/partialV (D ε) (r ε) (Elem.uEps ε,V))=
        (1-ε)^2*Real.log (γ ε V)+ε*(2-ε)*Real.log 2) :
    ∃ E : ℝ → ℝ → ℝ, ∃ C > 0,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0, |E ε V| ≤ C*ε) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
        hawkingMass Λ (D ε) (Ω ε) (r ε) (Elem.uEps ε,V)-1=
          |Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+E ε V)) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
        hawkingMass Λ (D ε) (Ω ε) (r ε) (Elem.uEps ε,V)<1) := by
  let g := fun ε V => γ ε V/((4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ))-1
  let d := fun ε V => r ε (Elem.uEps ε,V)/|Elem.uEps ε|-1/2
  let e := fun ε V => 4*partialU (D ε) (r ε) (Elem.uEps ε,V)+2
  let M := max Cγ (max Cr (4*Cu))
  have herrors : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      |g ε V| ≤ M*ε ∧ |d ε V| ≤ M*ε ∧ |e ε V| ≤ M*ε := by
    filter_upwards [hgamma,hradius,hincoming,Elem.bn01_rpow_le_eps hδ,
      Elem.bn01_rpow_le_eps (show 0 < a+1 by linarith),self_mem_nhdsWithin]
      with ε hg hr hu hcut hcutA hε V hV
    have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
    have hd := bn03_relative_radius_error hU (hr V hV)
    have he : |e ε V| ≤ (4*Cu)*|Elem.uEps ε|^(a+1) := by
      have heq : e ε V=4*(partialU (D ε) (r ε) (Elem.uEps ε,V)+1/2) := by
        dsimp [e]; ring
      rw [heq,abs_mul,show |(4:ℝ)|=4 by norm_num]
      exact (mul_le_mul_of_nonneg_left (hu V hV) (by norm_num)).trans_eq (by ring)
    refine ⟨?_,?_,?_⟩
    · exact ((hg V hV).trans (mul_le_mul_of_nonneg_left hcut hCγ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
    · exact (hd.trans (mul_le_mul_of_nonneg_left hcutA hCr)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.le)
    · exact (he.trans (mul_le_mul_of_nonneg_left hcutA (by positivity))).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.le)
  obtain ⟨K,hK,herror⟩ := bn03_normalized_mass_error (a := a) (Λ := Λ) herrors
  let E := fun ε V => bn03NormalizedMass a Λ (ε,g ε V,d ε V,e ε V)-(-8/(a+2)+1/4)
  have hmass : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      hawkingMass Λ (D ε) (Ω ε) (r ε) (Elem.uEps ε,V)-1=
        |Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+E ε V) := by
    filter_upwards [hpositive,hlog,self_mem_nhdsWithin] with ε hp hl hε V hV
    have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
    have hbase : 0 < (4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ) := by
      have ha2 : 0 < a+2 := by linarith
      exact mul_pos (div_pos (mul_pos (by norm_num) ha2) (abs_pos.mpr hΛ.ne))
        (Real.rpow_pos_of_pos hU _)
    have hg : γ ε V=(4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)*(1+g ε V) := by
      let b := (4*(a+2)/|Λ|)*|Elem.uEps ε|^(-2:ℝ)
      have hb : b ≠ 0 := hbase.ne'
      change γ ε V=b*(1+(γ ε V/b-1))
      rw [show 1+(γ ε V/b-1)=γ ε V/b by ring]
      field_simp [hb]
    have hd : r ε (Elem.uEps ε,V)=|Elem.uEps ε| * (1/2+d ε V) := by
      dsimp [d]
      field_simp
      ring
    have he : 4*partialU (D ε) (r ε) (Elem.uEps ε,V)=-2+e ε V := by
      dsimp [e]; ring
    have hn := bn03_physical_mass_normalization ha hΛ hε (hp V hV).1
      (hp V hV).2.1 (hp V hV).2.2 hg (hl V hV) hd he
    convert hn using 1
    dsimp only [E]
    ring
  have herr : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0, |E ε V| ≤ K*ε := herror
  have hstrict := bn03_uniform_mass_sign ha ha1 hΛ herr hmass
  refine ⟨E,max 1 K,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_,hmass,hstrict⟩
  filter_upwards [herr,self_mem_nhdsWithin] with ε he hε V hV
  exact (he V hV).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)

end CriticalCollapse.BnChainA
