module

public import CriticalCollapse.Proofs.Reg41.GoodV
public import CriticalCollapse.Proofs.Reg41.R0Radius

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#R0-order01, R0.3/R0.6:
expand a Raychaudhuri constraint using the logarithmic lapse derivative. -/
theorem reg41_ray_expanded {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {Ω ρ : ℝ × ℝ → ℝ} (hΩ : DifferentiableOn ℝ Ω D) (hρ : DifferentiableOn ℝ ρ D)
    (hpos : ∀ q ∈ D, 0 < Ω q) {p : ℝ × ℝ} (hp : p ∈ D) (e : ℝ × ℝ) (r a : ℝ)
    (hRay : fderivWithin ℝ (fun q => (Ω q)⁻¹ * ρ q) D p e = -((Ω p)⁻¹ * r * a ^ 2)) :
    fderivWithin ℝ ρ D p e =
      ρ p * fderivWithin ℝ (fun q => Real.log (Ω q)) D p e - r * a ^ 2 := by
  let ψ := fun q => (Ω q)⁻¹ * ρ q
  have hψ : DifferentiableOn ℝ ψ D := (hΩ.inv fun q hq => (hpos q hq).ne').mul hρ
  have heq : EqOn (fun q => Ω q * ψ q) ρ D := by
    intro q hq
    dsimp [ψ]
    rw [← mul_assoc, mul_inv_cancel₀ (hpos q hq).ne', one_mul]
  have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L e)
    (fderivWithin_congr heq (heq hp))
  rw [fderivWithin_fun_mul (hD p hp) (hΩ p hp) (hψ p hp)] at hd
  have hl := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L e)
    (fderivWithin.log (hΩ p hp) (hpos p hp).ne' (hD p hp))
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hd hl
  change Ω p * fderivWithin ℝ ψ D p e + ψ p * fderivWithin ℝ Ω D p e = _ at hd
  change fderivWithin ℝ ψ D p e = _ at hRay
  rw [hRay] at hd
  rw [hl, ← hd]
  dsimp [ψ]
  field_simp [(hpos p hp).ne']
  ring

/-- Graph node B0-REG41#R0-order01, R0.3:
(Ray v) gives the algebraic expression for the second pure-V radius derivative. -/
theorem reg41_radius_VV {n : ℕ} {Λ uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    EqOn (partialV (toUV n '' regionII n Λ uIn) (partialV (toUV n '' regionII n Λ uIn) r))
      (fun q => partialV (toUV n '' regionII n Λ uIn) r q *
        partialV (toUV n '' regionII n Λ uIn) (fun p => Real.log (Ω2 p)) q +
        -(r q * (partialV (toUV n '' regionII n Λ uIn) φ q *
          partialV (toUV n '' regionII n Λ uIn) φ q))) (toUV n '' regionII n Λ uIn) := by
  obtain ⟨_, hU, hΩ, hr, _, hpos, heqs⟩ := h.smoothSolution 2 le_rfl
  intro p hp
  have hρ := Calc.contDiffOn_partialV hU hr
  have hh := reg41_ray_expanded hU (hΩ.differentiableOn (by norm_num))
    (hρ.differentiableOn (by norm_num)) hpos hp (0, 1) (r p)
    (partialV (toUV n '' regionII n Λ uIn) φ p) ((heqs p hp).2.2.2.2)
  simpa only [partialV, pow_two, sub_eq_add_neg] using hh

/-- Graph node B0-REG41#R0-order01, R0.3:
all pure-V radius derivatives through order four extend continuously. -/
theorem b0Reg41R0_radiusPureV {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41GoodV (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 4 r := by
  let R := toUV n '' regionII n Λ uIn
  let C := coneC0minus uIn
  let l := fun p => Real.log (Ω2 p)
  obtain ⟨_, hU, _, _, _, _, _⟩ := h.smoothSolution 2 le_rfl
  have hrs : Reg41Smooth R r := fun k =>
    (h.smoothSolution (k + 2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)
  have hφs : Reg41Smooth R φ := fun k =>
    (h.smoothSolution (k + 2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)
  have hls : Reg41Smooth R l := fun k =>
    ((h.smoothSolution (k + 2) (by omega)).2.2.1.log
      fun p hp => ((h.smoothSolution 2 le_rfl).2.2.2.2.2.1 p hp).ne').of_le
        (by norm_cast; omega)
  have hφV : Reg41GoodV R C 2 (partialV R φ) := by
    intro j hj
    rw [← reg41PureVWord_succ']
    exact (h.pureVExtensions (j + 1) (by omega) (by omega)).1
  have hlV : Reg41GoodV R C 2 (partialV R l) := by
    intro j hj
    rw [← reg41PureVWord_succ']
    exact (h.pureVExtensions (j + 1) (by omega) (by omega)).2
  obtain ⟨r', ρ', hrc, hre, hρc, hρe⟩ := b0Reg41R0_radius hn hΛ h
  have hr0 : Reg41Ext R C r := ⟨r', hrc, hre⟩
  have hr1 : Reg41GoodV R C 1 r := reg41GoodV_succ.2
    ⟨hr0, reg41GoodV_zero.2 ⟨ρ', hρc, hρe⟩⟩
  have step : ∀ m ≤ 2, Reg41GoodV R C (m + 1) r → Reg41GoodV R C (m + 2) r := by
    intro m hm hrg
    have hrm := reg41GoodV_mono (show m ≤ m + 1 by omega) hrg
    have hρm := (reg41GoodV_succ.1 hrg).2
    have hsρ := reg41Smooth_partialV hU hrs
    have hsφ := reg41Smooth_partialV hU hφs
    have hsl := reg41Smooth_partialV hU hls
    have hH := reg41GoodV_add hU m (reg41Smooth_mul hsρ hsl)
      (reg41Smooth_neg (reg41Smooth_mul hrs (reg41Smooth_mul hsφ hsφ)))
      (reg41GoodV_mul hU m hsρ hsl hρm (reg41GoodV_mono hm hlV))
      (reg41GoodV_neg hU m (reg41Smooth_mul hrs (reg41Smooth_mul hsφ hsφ))
        (reg41GoodV_mul hU m hrs (reg41Smooth_mul hsφ hsφ) hrm
          (reg41GoodV_mul hU m hsφ hsφ (reg41GoodV_mono hm hφV)
            (reg41GoodV_mono hm hφV))))
    apply reg41GoodV_succ.2
    refine ⟨hr0, reg41GoodV_succ.2 ⟨⟨ρ', hρc, hρe⟩, ?_⟩⟩
    exact reg41GoodV_congr (reg41_radius_VV h).symm hH
  exact step 2 (by omega) (step 1 (by omega) (step 0 (by omega) hr1))

end CriticalCollapse.B0
