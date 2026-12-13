module

public import CriticalCollapse.Proofs.Gt14p2.RadialTaylor

@[expose] public section

namespace CriticalCollapse.GT14p2

open Set DoubleNull CentreExt

/-- Graph node GT-14p#constraints-and-rc:
Taylor's theorem gives `g(ρ) ≥ ρ - 4Mρ³/3` for the centre radial jets and a third derivative
bounded by `8M`. All derivatives are within the closed interval. -/
theorem gt14p_taylor_lower_bound {ρ M : ℝ} {g : ℝ → ℝ} (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ 3 g (Icc 0 ρ)) (hg0 : g 0 = 0)
    (hg1 : derivWithin g (Icc 0 ρ) 0 = 1)
    (hg2 : iteratedDerivWithin 2 g (Icc 0 ρ) 0 = 0)
    (hg3 : ∀ s ∈ Icc 0 ρ, |iteratedDerivWithin 3 g (Icc 0 ρ) s| ≤ 8*M) :
    ρ - (4/3 : ℝ)*M*ρ^3 ≤ g ρ := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin 2 g (Icc 0 ρ)) (Icc 0 ρ) :=
    hg.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hρ)
  have hu : uIcc 0 ρ = Icc 0 ρ := uIcc_of_le hρ.le
  have ho : uIoo 0 ρ = Ioo 0 ρ := uIoo_of_lt hρ
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange (n := 2) (ne_of_lt hρ)
    (show ContDiffOn ℝ 2 g (uIcc 0 ρ) by rw [hu]; exact hg.of_le (by norm_num))
    (show DifferentiableOn ℝ (iteratedDerivWithin 2 g (uIcc 0 ρ)) (uIoo 0 ρ) by
      rw [hu, ho]; exact hd.mono Ioo_subset_Icc_self)
  rw [ho] at hs
  rw [hu] at he
  have hpoly : taylorWithinEval g 2 (Icc 0 ρ) 0 ρ = ρ := by
    rw [show (2 : ℕ) = 1+1 from rfl, taylorWithinEval_succ,
      show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [hg0, hg1, hg2, iteratedDerivWithin_one]
  rw [hpoly] at he
  norm_num at he
  have hl := (abs_le.mp (hg3 s ⟨hs.1.le, hs.2.le⟩)).1
  have hm := mul_le_mul_of_nonneg_right hl (pow_nonneg hρ.le 3)
  nlinarith

/-- Graph node GT-14p#constraints-and-rc, RC clause:
a bound `M` on the third coordinate derivatives and `δ²M < 3` imply positive radius off Γ. -/
theorem gt14p_radius_pos {t₀ δ Λ M : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ)
    (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle t₀ (t₀+δ)) Ω2 r φ)
    (hd : CentreData t₀ (t₀+δ) Ω2 r φ F)
    (hM : ∀ p ∈ centreTriangle t₀ (t₀+δ), ∀ d : Fin 3 → Fin 2,
      |iteratedFDerivWithin ℝ 3 r (centreTriangle t₀ (t₀+δ)) p
        (fun i => if d i = 0 then (1,0) else (0,1))| ≤ M)
    (hsmall : δ^2*M < 3) {p : ℝ × ℝ}
    (hp : p ∈ centreTriangle t₀ (t₀+δ)) (hsep : p.1 < p.2) : 0 < r p := by
  let t := (p.1+p.2)/2
  let ρ := (p.2-p.1)/2
  let D := centreTriangle t₀ (t₀+δ)
  let g := r ∘ radialLine t
  have hab : t₀ < t₀+δ := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have ht : t ∈ Icc t₀ (t₀+δ) := by
    change t₀ ≤ (p.1+p.2)/2 ∧ (p.1+p.2)/2 ≤ t₀+δ
    constructor <;> linarith [hp.1, hp.2.1, hp.2.2]
  have hm : MapsTo (radialLine t) (Icc 0 ρ) D := by
    intro s hs
    change t₀ ≤ t-s ∧ t-s ≤ t+s ∧ t+s ≤ t₀+δ
    dsimp [t, ρ] at *
    exact ⟨by linarith [hp.1, hs.2], by linarith [hs.1], by linarith [hp.2.2, hs.2]⟩
  have hzero : radialLine t 0 = (t,t) := by simp [radialLine]
  have hend : radialLine t ρ = p := by
    ext <;> dsimp [radialLine, t, ρ] <;> ring
  have hz : (0 : ℝ) ∈ Icc 0 ρ := ⟨le_rfl, hρ.le⟩
  have hl : ContDiff ℝ 3 (radialLine t) := by unfold radialLine; fun_prop
  have hg : ContDiffOn ℝ 3 g (Icc 0 ρ) := h.contDiffOn_r.comp hl.contDiffOn hm
  have hg0 : g 0 = 0 := by
    change r (radialLine t 0) = 0
    rw [hzero]
    exact (hd t ht).1
  have hg1 : derivWithin g (Icc 0 ρ) 0 = 1 := by
    rw [gt14p_radial_first_derivative hρ (h.contDiffOn_r.differentiableOn (by norm_num)) hm hz,
      hzero]
    exact (hd t ht).2.1
  have hr2 : ContDiffOn ℝ 2 r D := h.contDiffOn_r.of_le (by norm_num)
  have hg2 : iteratedDerivWithin 2 g (Icc 0 ρ) 0 = 0 := by
    rw [gt14p_radial_second_derivative hρ h.uniqueDiffOn hr2 hm hz, hzero,
      gt14p_radial_second_tensor h.uniqueDiffOn hr2 (show (t,t) ∈ D from ⟨ht.1, le_rfl, ht.2⟩)]
    obtain ⟨huu, huv, hvu, hvv⟩ := gt14p_centre_second_jets hab h hd ht
    rw [huu, huv, hvu, hvv]
    ring
  have hg3 : ∀ s ∈ Icc 0 ρ, |iteratedDerivWithin 3 g (Icc 0 ρ) s| ≤ 8*M := by
    intro s hs
    rw [gt14p_radial_third_derivative hρ h.uniqueDiffOn h.contDiffOn_r hm hs]
    have hh := gt14p_radial_tensor_bound
      (iteratedFDerivWithin ℝ 3 r D (radialLine t s)) (hM _ (hm hs))
    norm_num at hh
    exact hh
  have hlo := gt14p_taylor_lower_bound hρ hg hg0 hg1 hg2 hg3
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p hp (fun _ => 0))
  have hρδ : 2*ρ ≤ δ := by dsimp [ρ]; linarith [hp.1, hp.2.2]
  have hsquare : 4*ρ^2 ≤ δ^2 := by nlinarith
  have hprod : 4*ρ^2*M < 3 := by
    have hh := mul_le_mul_of_nonneg_right hsquare hM0
    nlinarith
  have hfactor : 0 < 1 - (4/3 : ℝ)*M*ρ^2 := by nlinarith
  have hpositive := mul_pos hρ hfactor
  have hgp : g ρ = r p := by change r (radialLine t ρ) = r p; rw [hend]
  rw [hgp] at hlo
  nlinarith

end CriticalCollapse.GT14p2
