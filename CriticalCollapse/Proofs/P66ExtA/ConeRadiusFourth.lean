module

public import CriticalCollapse.Proofs.P66ExtA.Transfer

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition#cone-data-hypotheses
(TeX L.2793 and Prop. 5.1): commute the outgoing Raychaudhuri equation
twice along the closed outgoing interval to obtain the fourth radius jet. -/
theorem coneRadiusFourth_from_ray {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {r ω φ : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r S)
    (hω : ContDiffOn ℝ 3 ω S) (hφ : ContDiffOn ℝ 3 φ S)
    (hRay : ∀ w ∈ S, iteratedDerivWithin 2 r S w =
      derivWithin ω S w * derivWithin r S w - r w * (derivWithin φ S w)^2) :
    ∀ w ∈ S,
      iteratedDerivWithin 4 r S w =
        iteratedDerivWithin 3 ω S w * derivWithin r S w +
        2 * iteratedDerivWithin 2 ω S w * iteratedDerivWithin 2 r S w +
        derivWithin ω S w * iteratedDerivWithin 3 r S w -
        iteratedDerivWithin 2 r S w * (derivWithin φ S w)^2 -
        4 * derivWithin r S w * derivWithin φ S w * iteratedDerivWithin 2 φ S w -
        2 * r w * (iteratedDerivWithin 2 φ S w)^2 -
        2 * r w * derivWithin φ S w * iteratedDerivWithin 3 φ S w := by
  have jet {f : ℝ → ℝ} {j k : ℕ} (hf : ContDiffOn ℝ k f S) (hj : j < k)
      {w : ℝ} (hw : w ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j f S) (iteratedDerivWithin (j+1) f S w) S w := by
    simpa only [iteratedDerivWithin_succ] using
      (hf.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hS w hw).hasDerivWithinAt
  have hThird (w : ℝ) (hw : w ∈ S) :
      iteratedDerivWithin 3 r S w =
        iteratedDerivWithin 2 ω S w * derivWithin r S w +
        derivWithin ω S w * iteratedDerivWithin 2 r S w -
        derivWithin r S w * (derivWithin φ S w)^2 -
        2 * r w * derivWithin φ S w * iteratedDerivWithin 2 φ S w := by
    have dR := (hr.differentiableOn (by norm_num) w hw).hasDerivWithinAt
    have dR₁ := jet hr (show 1 < 4 by omega) hw
    have dO₁ := jet hω (show 1 < 3 by omega) hw
    have dP₁ := jet hφ (show 1 < 3 by omega) hw
    simp only [iteratedDerivWithin_one] at dR₁ dO₁ dP₁
    have d := (dO₁.mul dR₁).sub (dR.mul (dP₁.pow 2))
    have e := ((jet hr (show 2 < 4 by omega) hw).congr_of_mem
      (fun z hz => (hRay z hz).symm) hw).derivWithin (hS w hw)
    have he := e.symm.trans (d.derivWithin (hS w hw))
    simp only [Pi.pow_apply] at he
    convert he using 1
    ring
  intro w hw
  have dR := (hr.differentiableOn (by norm_num) w hw).hasDerivWithinAt
  have dR₁ := jet hr (show 1 < 4 by omega) hw
  have dR₂ := jet hr (show 2 < 4 by omega) hw
  have dO₁ := jet hω (show 1 < 3 by omega) hw
  have dO₂ := jet hω (show 2 < 3 by omega) hw
  have dP₁ := jet hφ (show 1 < 3 by omega) hw
  have dP₂ := jet hφ (show 2 < 3 by omega) hw
  simp only [iteratedDerivWithin_one] at dR₁ dO₁ dP₁
  have d := (((dO₂.mul dR₁).add (dO₁.mul dR₂)).sub (dR₁.mul (dP₁.pow 2))).sub
    (((dR.const_mul 2).mul dP₁).mul dP₂)
  have e := ((jet hr (show 3 < 4 by omega) hw).congr_of_mem
    (fun z hz => (hThird z hz).symm) hw).derivWithin (hS w hw)
  have he := e.symm.trans (d.derivWithin (hS w hw))
  simp only [Pi.pow_apply, Pi.mul_apply] at he
  convert he using 1
  ring

/-- Graph node P:exterior-region-epsilon-proposition#cone-data-hypotheses
(TeX L.2793): weighted outgoing data and the commuted Ray equation
give the fourth radius estimate with a constant fixed before the cone. -/
theorem coneRadiusFourth_weighted {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {r ω φ : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r S)
    (hω : ContDiffOn ℝ 3 ω S) (hφ : ContDiffOn ℝ 3 φ S)
    (hRay : ∀ w ∈ S, iteratedDerivWithin 2 r S w =
      derivWithin ω S w * derivWithin r S w - r w * (derivWithin φ S w)^2)
    {B U β : ℝ} (hB : 0 ≤ B) (hU : 0 < U)
    (hRows : ∀ w ∈ S,
      |r w| ≤ B*U ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j r S w| ≤ B*U^((j : ℝ)*β+1)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ω S w| ≤ B*U^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φ S w| ≤ B*U^((j : ℝ)*β))) :
    ∀ w ∈ S, |iteratedDerivWithin 4 r S w| ≤ (4*B^2+9*B^3)*U^(4*β+1) := by
  intro w hw
  let t := U^β
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp (j : ℕ) : U^((j : ℝ)*β) = t^j := by
    rw [mul_comm, Real.rpow_mul_natCast hU.le]
  have hpr (j : ℕ) : U^((j : ℝ)*β+1) = t^j*U := by
    rw [Real.rpow_add hU, hp, Real.rpow_one]
  obtain ⟨r₀,rJ,oJ,pJ⟩ := hRows w hw
  have r₁ := rJ 1 (by norm_num [Icc])
  have r₂ := rJ 2 (by norm_num [Icc])
  have r₃ := rJ 3 (by norm_num [Icc])
  have o₁ := oJ 1 (by norm_num [Icc])
  have o₂ := oJ 2 (by norm_num [Icc])
  have o₃ := oJ 3 (by norm_num [Icc])
  have p₁ := pJ 1 (by norm_num [Icc])
  have p₂ := pJ 2 (by norm_num [Icc])
  have p₃ := pJ 3 (by norm_num [Icc])
  rw [hpr 1,iteratedDerivWithin_one,pow_one] at r₁
  rw [hpr 2] at r₂
  rw [hpr 3] at r₃
  rw [hp 1,iteratedDerivWithin_one,pow_one] at o₁ p₁
  rw [hp 2] at o₂ p₂
  rw [hp 3] at o₃ p₃
  have hp4 : U^(4*β+1) = t^4*U := by
    simpa only [Nat.cast_ofNat] using hpr 4
  have subBound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  rw [hp4, coneRadiusFourth_from_ray hS hr hω hφ hRay w hw]
  calc
    _ ≤ |iteratedDerivWithin 3 ω S w * derivWithin r S w| +
        |2 * iteratedDerivWithin 2 ω S w * iteratedDerivWithin 2 r S w| +
        |derivWithin ω S w * iteratedDerivWithin 3 r S w| +
        |iteratedDerivWithin 2 r S w * (derivWithin φ S w)^2| +
        |4 * derivWithin r S w * derivWithin φ S w * iteratedDerivWithin 2 φ S w| +
        |2 * r w * (iteratedDerivWithin 2 φ S w)^2| +
        |2 * r w * derivWithin φ S w * iteratedDerivWithin 3 φ S w| := by
      apply (subBound _ _).trans
      apply add_le_add_left
      apply (subBound _ _).trans
      apply add_le_add_left
      apply (subBound _ _).trans
      apply add_le_add_left
      apply (subBound _ _).trans
      apply add_le_add_left
      apply (abs_add_le _ _).trans
      exact add_le_add_left (abs_add_le _ _) _
    _ ≤ B*t^3*(B*(t*U)) + 2*(B*t^2)*(B*(t^2*U)) + B*t*(B*(t^3*U)) +
        (B*(t^2*U))*(B*t)^2 + 4*(B*(t*U))*(B*t)*(B*t^2) +
        2*(B*U)*(B*t^2)^2 + 2*(B*U)*(B*t)*(B*t^3) := by
      simp only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,show |(4:ℝ)| = 4 by norm_num]
      gcongr
    _ = _ := by ring

end CriticalCollapse.P66ExtA
