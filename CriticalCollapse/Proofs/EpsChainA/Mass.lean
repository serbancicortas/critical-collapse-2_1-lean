module

public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(source L2343, L2356–2357), algebraic intermediate: the source logarithmic
identity gives exactly the inverse-gamma factor in the mass formula. -/
theorem inverseGammaScaling {g ge eps : ℝ} (hg : 0 < g) (hge : 0 < ge)
    (hlog : Real.log ge = (1-eps)^2*Real.log g+eps*(2-eps)*Real.log 2) :
    ge⁻¹ = g⁻¹*(2 : ℝ)^(-eps*(2-eps))*g^(eps*(2-eps)) := by
  have hformula : ge = (2 : ℝ)^(eps*(2-eps))*g^((1-eps)^2) := by
    apply Real.log_injOn_pos hge (show 0 < (2 : ℝ)^(eps*(2-eps))*g^((1-eps)^2) from
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hg _))
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hg _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow hg, hlog]
    ring
  have hp : g^(eps*(2-eps))*g^((1-eps)^2) = g := by
    rw [← Real.rpow_add hg, show eps*(2-eps)+(1-eps)^2 = 1 by ring, Real.rpow_one]
  have hp' : g^(eps*(2-eps)) = g/g^((1-eps)^2) :=
    (eq_div_iff (Real.rpow_pos_of_pos hg _).ne').mpr hp
  rw [hformula, mul_inv_rev, show -eps*(2-eps) = -(eps*(2-eps)) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hp']
  field_simp

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(source L2356–2357), analytic intermediate on frozen spacetime carriers.
The actual Hawking mass has the displayed source expansion with the EXACT
error 4(partialU r+1/2); its bound preserves the input constant's scope.
This helper does not claim to supply the radius estimate. -/
theorem hawkingMassOnCEps_of_traceEstimates
    {D : Set (ℝ × ℝ)} {S : Set (ℝ × ℝ)} {Lambda eps a s C : ℝ}
    {O r g : ℝ × ℝ → ℝ}
    (hg : ∀ p ∈ S, 0 < g p)
    (hge : ∀ p ∈ S, 0 < O p / partialV D r p)
    (hlog : ∀ p ∈ S,
      Real.log (O p / partialV D r p) =
        (1-eps)^2*Real.log (g p)+eps*(2-eps)*Real.log 2)
    (hdu : ∀ p ∈ S, |partialU D r p+1/2| ≤ C*|a|^s) :
    ∃ error : ℝ × ℝ → ℝ, ∀ p ∈ S,
      |error p| ≤ (4*C)*|a|^s ∧
      hawkingMass Lambda D O r p =
        ((-2+error p)/g p)*(2 : ℝ)^(-eps*(2-eps))*(g p)^(eps*(2-eps))-
          Lambda*(r p)^2+1 := by
  refine ⟨fun p => 4*(partialU D r p+1/2),?_⟩
  intro p hp
  have hi := inverseGammaScaling (hg p hp) (hge p hp) (hlog p hp)
  refine ⟨?_,?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [mul_le_mul_of_nonneg_left (hdu p hp) (by norm_num : (0 : ℝ) ≤ 4)]
  · have hm : hawkingMass Lambda D O r p =
        4*partialU D r p*(O p/partialV D r p)⁻¹-Lambda*(r p)^2+1 := by
      simp only [hawkingMass, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rw [hm, hi]
    ring

end CriticalCollapse.EpsChainA
