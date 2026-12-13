module

public import CriticalCollapse.Proofs.Remainder.ExteriorJetTransport

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1 (T-phiVV): the exact square-root
integrating factor gives the required source power, uniformly in the
incoming endpoint. This analytic transport includes the radius factors,
the full endpoint epsilon gain, and division by the positive radius. -/
theorem exterior_scalar_jet_transport {a b A η ε E B C S : ℝ}
    (hab : a < b) (hb : b < 0) (hA : 0 ≤ A-1/2-η)
    (hε : 0 ≤ ε) (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 ≤ C) (hS : 0 < S)
    {R dR f df G : ℝ → ℝ}
    (hR : ∀ u ∈ Icc a b, HasDerivWithinAt R (dR u) (Icc a b) u)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (df u) (Icc a b) u)
    (hsize : ∀ u ∈ Icc a b, |u|/S ≤ R u ∧ R u ≤ S*|u|)
    (hODE : ∀ u ∈ Icc a b, 2*df u+(dR u/R u)*f u = G u)
    (hsource : ∀ u ∈ Icc a b, |G u| ≤ C*ε*|u|^(A-1-η))
    (hsmall : |b|^η ≤ E*ε) (hedge : |f b| ≤ B*|b|^A) :
    ∀ u ∈ Icc a b, |f u| ≤ S*(B*E+C/2)*ε*|u|^(A-η) := by
  let g := fun u => Real.sqrt (R u)*f u
  let dg := fun u => Real.sqrt (R u)*G u/2
  have hpos (u : ℝ) (hu : u ∈ Icc a b) : 0 < R u :=
    (div_pos (abs_pos.mpr (hu.2.trans_lt hb).ne) hS).trans_le (hsize u hu).1
  have hroot (u : ℝ) (hu : u ∈ Icc a b) :
      |Real.sqrt (R u)| ≤ Real.sqrt S*|u|^(1/2:ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul hS.le]
    exact Real.sqrt_le_sqrt (hsize u hu).2
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u := by
    intro u hu
    have hd := ((hR u hu).sqrt (hpos u hu).ne').mul (hf u hu)
    have he : dR u/(2*Real.sqrt (R u))*f u+Real.sqrt (R u)*df u = dg u := by
      dsimp only [dg]
      have hr := hpos u hu
      have hs := (Real.sqrt_pos.mpr hr).ne'
      have hsq := Real.sq_sqrt hr.le
      have HH := hODE u hu
      field_simp [hr.ne'] at HH
      field_simp [hs]
      rw [hsq]
      linear_combination HH
    convert hd using 1
    exact he.symm
  have hsourceG : ∀ u ∈ Icc a b,
      |dg u| ≤ (Real.sqrt S*C/2)*ε*|u|^((A+1/2)-1-η) := by
    intro u hu
    have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
    have H := weighted_mul hx (Real.sqrt_nonneg S) (mul_nonneg hC hε)
      (hroot u hu) (hsource u hu)
    dsimp only [dg]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤2)).trans_eq
    congr 1 <;> ring
  have hedgeG : |g b| ≤ (Real.sqrt S*B)*|b|^(A+1/2) := by
    have H := weighted_mul (abs_pos.mpr hb.ne) (Real.sqrt_nonneg S) hB
      (hroot b ⟨hab.le,le_rfl⟩) hedge
    convert H using 1 <;> congr 1 <;> ring
  have H := exterior_jet_transport hab hb (by linarith only [hA] : 0 ≤ (A+1/2)-1-η)
    hε hE (mul_nonneg (Real.sqrt_nonneg S) hB) (by positivity : 0 ≤ Real.sqrt S*C/2)
    hsmall hderiv hsourceG hedgeG
  intro u hu
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hrootLower : Real.sqrt |u| ≤ Real.sqrt S*Real.sqrt (R u) := by
    rw [← Real.sqrt_mul hS.le]
    apply Real.sqrt_le_sqrt
    exact ((div_le_iff₀ hS).mp (hsize u hu).1).trans_eq (mul_comm _ _)
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hx)).mp
  calc
    |f u| *Real.sqrt |u| ≤ |f u| *(Real.sqrt S*Real.sqrt (R u)) :=
      mul_le_mul_of_nonneg_left hrootLower (abs_nonneg _)
    _ = Real.sqrt S*|g u| := by dsimp [g]; rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    _ ≤ Real.sqrt S*((Real.sqrt S*B*E+Real.sqrt S*C/2)*ε*|u|^((A+1/2)-η)) :=
      mul_le_mul_of_nonneg_left (H u hu) (Real.sqrt_nonneg _)
    _ = (S*(B*E+C/2)*ε*|u|^(A-η))*Real.sqrt |u| := by
      have hp : |u|^((A+1/2)-η) = |u|^(A-η)*Real.sqrt |u| := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]
        congr 1
        ring
      rw [hp]
      calc
        _ = (Real.sqrt S)^2*(B*E+C/2)*ε*|u|^(A-η)*Real.sqrt |u| := by ring
        _ = _ := by rw [Real.sq_sqrt hS.le]

end CriticalCollapse.Remainder
