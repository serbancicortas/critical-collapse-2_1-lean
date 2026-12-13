module

public import CriticalCollapse.Proofs.LocexLean.Trapezoid

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Loc4 Loc4b

/-- Graph node LOCEX-E: the scalar energy density
and temporal flux are C¹ within every domain on which φ is C². -/
theorem locexE_flux_regular {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ D) :
    ContDiffOn ℝ 1 (energyDensity D φ) D ∧ ContDiffOn ℝ 1 (energyTimeFlux D φ) D := by
  have hu : ContDiffOn ℝ 1 (partialU D φ) D := contDiffOn_dirD (e := (1,0)) hD hφ
  have hv : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_dirD (e := (0,1)) hD hφ
  exact ⟨(hu.pow 2).add (hv.pow 2),contDiffOn_const.mul (hv.mul hu)⟩

/-- Graph node LOCEX-E: the exact scalar energy
flux identity on a positive-radius cutoff trapezoid, with both null boundary squares.
This identity uses only within-domain C² regularity, and the PDE enters as a proved multiplier. -/
theorem locexE_cutoff_scalar_identity {K : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε < s)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hK : UniqueDiffOn ℝ K) (hcl : K ⊆ closure (interior K)) (hφ : ContDiffOn ℝ 2 φ K)
    (heq : ∀ p ∈ K, partialU K (partialU K φ) p - partialV K (partialV K φ) p +
      partialU K r p/r p*partialU K φ p = partialV K r p/r p*partialV K φ p) :
    (∫ t in (u+s)..(v-s), energyDensity K φ (s,t)) +
      (∫ ρ in ε..s, (partialV K φ (ρ,u+ρ)+partialU K φ (ρ,u+ρ))^2) +
      (∫ ρ in ε..s, (partialV K φ (ρ,v-ρ)-partialU K φ (ρ,v-ρ))^2) =
      (∫ t in (u+ε)..(v-ε), energyDensity K φ (ε,t)) +
      ∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ),
        2*(partialV K r (ρ,t)/r (ρ,t))*partialV K φ (ρ,t)*partialU K φ (ρ,t) -
        2*(partialU K r (ρ,t)/r (ρ,t))*partialU K φ (ρ,t)^2 := by
  obtain ⟨hP,hQ⟩ := locexE_flux_regular hK hφ
  have he := locexE_cutoff_flux hεs hm hP hQ
  have hl : (∫ ρ in ε..s, energyDensity K φ (ρ,u+ρ)-energyTimeFlux K φ (ρ,u+ρ)) =
      ∫ ρ in ε..s, (partialV K φ (ρ,u+ρ)+partialU K φ (ρ,u+ρ))^2 := by
    apply intervalIntegral.integral_congr
    intro ρ _
    exact (locexE_nullFluxes K φ (ρ,u+ρ)).1
  have hr : (∫ ρ in ε..s, energyDensity K φ (ρ,v-ρ)+energyTimeFlux K φ (ρ,v-ρ)) =
      ∫ ρ in ε..s, (partialV K φ (ρ,v-ρ)-partialU K φ (ρ,v-ρ))^2 := by
    apply intervalIntegral.integral_congr
    intro ρ _
    exact (locexE_nullFluxes K φ (ρ,v-ρ)).2
  rw [hl,hr] at he
  have hbulk : (∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ),
      partialU K (energyDensity K φ) (ρ,t)+partialV K (energyTimeFlux K φ) (ρ,t)) =
      ∫ ρ in ε..s, ∫ x in (0 : ℝ)..1, (v-u-2*ρ)*
      (2*(partialV K r (trapezoidMap u v (ρ,x))/r (trapezoidMap u v (ρ,x)))*
        partialV K φ (trapezoidMap u v (ρ,x))*partialU K φ (trapezoidMap u v (ρ,x)) -
        2*(partialU K r (trapezoidMap u v (ρ,x))/r (trapezoidMap u v (ρ,x)))*
        partialU K φ (trapezoidMap u v (ρ,x))^2) := by
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hεs.le] at hρ
    dsimp only
    rw [← locexE_slice_substitution
      (fun q => partialU K (energyDensity K φ) q+partialV K (energyTimeFlux K φ) q) u v ρ]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only
    have hmem : (ρ,x) ∈ Icc ε s ×ˢ Icc (0 : ℝ) 1 := ⟨hρ,hx⟩
    rw [locexE_multiplier hK hφ (hm hmem) (hcl (hm hmem)) (heq _ (hm hmem))]
  rw [hbulk] at he
  have hb := fun ρ : ℝ => locexE_slice_substitution
    (fun q => 2*(partialV K r q/r q)*partialV K φ q*partialU K φ q -
      2*(partialU K r q/r q)*partialU K φ q^2) u v ρ
  simp_rw [hb] at he
  exact he

end CriticalCollapse.LocexLean
