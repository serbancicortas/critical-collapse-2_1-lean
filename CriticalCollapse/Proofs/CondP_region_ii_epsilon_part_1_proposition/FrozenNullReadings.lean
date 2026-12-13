module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.DifferenceReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem EpsChainB NCData FirstStripCorrected

set_option autoImplicit false

/-- The outgoing map in the frozen statement is the negative power chart
with exponent `1 - cε²` on the physical domain. -/
theorem firstStrip_frozenPowerEq {c ε v : ℝ} (hv : v < 0) :
    coordVEpsMap c ε v = negativePowerChart (1 - ((1-ε)*c)^2) v := by
  dsimp [coordVEpsMap,negativePowerChart]
  rw [abs_of_neg hv, show (1 : ℝ) / (2 * (1 / (2 * (1 - ((1-ε)*c)^2)))) =
    1 - ((1-ε)*c)^2 by
      simp only [div_eq_mul_inv, one_mul, mul_inv_rev, inv_inv]
      ring]

/-- Proposition 6.4, lines 2574–2582 and 2607–2612. Identify the two common-chart
operators with the physical incoming derivative and the frozen outgoing power
chart derivative, including the mixed radius derivative. -/
theorem firstStrip_frozenFieldReadings {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {S D Db P : Set (ℝ × ℝ)} {f g gPhys fPower : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1 - ε) * b0c n)^2)
    (hNeg : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D) (hSB : S ⊆ Db)
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ Db)
    (hP : UniqueDiffOn ℝ P) (hf : ContDiffOn ℝ 2 f D)
    (hg : ContDiffOn ℝ 2 g P) (hgPhys : ContDiffOn ℝ 2 gPhys Db)
    (hgEq : EqOn (g ∘ toUV n) gPhys S) :
    let F := fun p : ℝ × ℝ => (p.1,coordVEpsMap (b0c n) ε p.2)
    let T := toUV n '' S
    let T₁ := F '' S
    let f₀ := fun q : ℝ × ℝ => f (q.1,b0vOfV n q.2)
    T ⊆ P → EqOn (fPower ∘ F) f S → ∀ p ∈ S,
      let q := toUV n p
      let q₁ := F p
      differenceU T f₀ g q = partialU D f p - partialU Db gPhys p ∧
      differenceV T n ε f₀ g q = partialV T₁ fPower q₁ - partialV P g q ∧
      differenceV T n ε (partialU T f₀) (partialU T g) q =
        partialV T₁ (partialU T₁ fPower) q₁ - partialV P (partialU P g) q ∧
      partialU T₁ fPower q₁ = partialU D f p ∧
      partialU P g q = partialU Db gPhys p := by
  intro F T T₁ f₀ hTP hfEq p hp q q₁
  let b := 1 - ((1 - ε) * b0c n)^2
  let X := fun x : ℝ × ℝ => (x.1,negativePowerChart b x.2)
  let Y := fun x : ℝ × ℝ => (x.1,negativePowerChart b⁻¹ x.2)
  have hX : EqOn X F S := fun x hx => Prod.ext rfl (firstStrip_frozenPowerEq (hNeg x hx)).symm
  have hT₁ : X '' S = T₁ := hX.image_eq
  have hEq : EqOn (f ∘ Y) fPower T₁ := by
    rw [← hT₁]
    rintro _ ⟨x,hx,rfl⟩
    have hy : Y (X x) = x := Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg x hx))
    change f (Y (X x)) = fPower (X x)
    rw [hy,hX hx]
    exact (hfEq hx).symm
  have hq₁ : q₁ ∈ T₁ := mem_image_of_mem F hp
  have hC := firstStrip_frozenDifferenceReadings hn hb hNeg hSD hD hS hP hf hg hTP p hp
  change _ = partialU (X '' S) (f ∘ Y) (X p) - partialU P g q ∧
    _ = partialV (X '' S) (f ∘ Y) (X p) - partialV P g q ∧
    _ = partialV (X '' S) (partialU (X '' S) (f ∘ Y)) (X p) - partialV P (partialU P g) q at hC
  rw [hT₁,hX hp, Calc.partialU_congr hEq hq₁, Calc.partialV_congr hEq hq₁,
    Calc.partialV_congr (fun _ hz => Calc.partialU_congr hEq hz) hq₁] at hC
  have hU := (firstStrip_powerDerivativeReadings hb hNeg hSD hD hS hf p hp).1
  change partialU (X '' S) (f ∘ Y) (X p) = _ at hU
  rw [hT₁,hX hp,Calc.partialU_congr hEq hq₁] at hU
  let a : ℝ := 1 / (2 * (n : ℝ))
  have ha : 0 < a := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [a]; positivity
  let X₀ := fun x : ℝ × ℝ => (x.1,negativePowerChart a x.2)
  let Y₀ := fun x : ℝ × ℝ => (x.1,negativePowerChart a⁻¹ x.2)
  have hX₀ : EqOn X₀ (toUV n) S := fun x hx => Prod.ext rfl (by
    simp only [X₀, toUV, b0Vchart, negativePowerChart, abs_of_neg (hNeg x hx), a])
  have hT₀ : X₀ '' S = T := hX₀.image_eq
  have hBgEq : EqOn (gPhys ∘ Y₀) g T := by
    rw [← hT₀]
    rintro _ ⟨x,hx,rfl⟩
    have hy : Y₀ (X₀ x) = x := Prod.ext rfl (negativePowerChart_inverse ha.ne' (hNeg x hx))
    change gPhys (Y₀ (X₀ x)) = g (X₀ x)
    rw [hy,hX₀ hx]
    exact (hgEq hx).symm
  have hUT : UniqueDiffOn ℝ T := hT₀ ▸
    (negativePowerChart_nullReparam ha hNeg 2).uniqueDiffOn_image (by norm_num) hS
  have hq : q ∈ T := mem_image_of_mem (toUV n) hp
  have hBU := (firstStrip_powerDerivativeReadings ha hNeg hSB hB hS hgPhys p hp).1
  change partialU (X₀ '' S) (gPhys ∘ Y₀) (X₀ p) = _ at hBU
  rw [hT₀,hX₀ hp,Calc.partialU_congr hBgEq hq,
    Model2.partialU_subset hTP hUT hq (hg.differentiableOn (by norm_num) q (hTP hq))] at hBU
  exact ⟨by rw [← hU, ← hBU]; exact hC.1, hC.2.1, hC.2.2, hU, hBU⟩

/-- The frozen power-chart lapse ratio equals the physical lapse ratio.
The explicit Jacobian in the frozen lapse field cancels the Jacobian of
its within-domain radius derivative. -/
theorem firstStrip_frozenGammaPower {c ε : ℝ} {S D : Set (ℝ × ℝ)}
    {Ω r ΩPower rPower : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1-ε)*c)^2)
    (hNeg : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D)
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) :
    let F := fun p : ℝ × ℝ => (p.1, coordVEpsMap c ε p.2)
    let T := F '' S
    let m : ℝ := 1/(2*(1-((1-ε)*c)^2))
    EqOn (rPower ∘ F) r S →
    (∀ p ∈ S, ΩPower (F p) = 2*m*|coordVEpsMap c ε p.2|^(2*m-1)*Ω p) →
    EqOn (lapseGamma T ΩPower rPower ∘ F) (lapseGamma D Ω r) S := by
  intro F T m hrEq hΩ p hp
  let b := 1 - ((1-ε)*c)^2
  let X := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
  let Y := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
  have hX : EqOn X F S := fun x hx => Prod.ext rfl (firstStrip_frozenPowerEq (hNeg x hx)).symm
  have hT : X '' S = T := hX.image_eq
  have hEq : EqOn (r ∘ Y) rPower T := by
    rw [← hT]
    rintro _ ⟨x,hx,rfl⟩
    change r (Y (X x)) = rPower (X x)
    rw [show Y (X x) = x from Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg x hx)),hX hx]
    exact (hrEq hx).symm
  have hq : F p ∈ T := mem_image_of_mem F hp
  have hDer := (firstStrip_powerDerivativeReadings hb hNeg hSD hD hS hr p hp).2.1
  change partialV (X '' S) (r ∘ Y) (X p) = _ at hDer
  rw [hT,hX hp,Calc.partialV_congr hEq hq] at hDer
  have hv : 0 < -p.2 := neg_pos.mpr (hNeg p hp)
  have hm : 2*m = b⁻¹ := by
    change 2*(1/(2*b)) = b⁻¹
    rw [one_div,mul_inv_rev]
    ring
  have hJ : (b*(-p.2)^(b-1))⁻¹ = 2*m*|coordVEpsMap c ε p.2|^(2*m-1) := by
    rw [firstStrip_frozenPowerEq (hNeg p hp),hm]
    change (b*(-p.2)^(b-1))⁻¹ = b⁻¹*|-(-p.2)^b|^(b⁻¹-1)
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hv.le b)]
    rw [← Real.rpow_mul hv.le, mul_inv_rev, ← Real.rpow_neg hv.le,
      show b*(b⁻¹-1) = -(b-1) by rw [mul_sub,mul_inv_cancel₀ hb.ne']; ring]
    exact mul_comm _ _
  change ΩPower (F p)/partialV T rPower (F p) = Ω p/partialV D r p
  rw [hΩ p hp,← hJ,hDer]
  exact mul_div_mul_left _ _ (inv_ne_zero (mul_ne_zero hb.ne' (Real.rpow_pos_of_pos hv _).ne'))

end CriticalCollapse.Cond
