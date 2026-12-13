module

public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiSource
public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension
public import CriticalCollapse.Proofs.RiiOwnerB.GammaTailBound
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5, first paragraph): gamma has a
positive joint continuous extension, with both original comparison bounds on
C0-minus. The full C0B and pointwise DVPHI-B predecessor conclusions are kept;
the log-gamma tail is controlled by the actual scalar pointwise estimate. -/
theorem riiC0X_gamma_of_inputs {n : ℕ} (hn : 4 ≤ n) {c Λ uIn C₀ Cφ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1 : ℝ) 0) (hC₀ : 0 < C₀) (hCφ : 0 < Cφ)
    (O R Φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ) :
    let P := regionIIV n c Λ uIn
    (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) →
    (hRiiDvphiB : ∀ p ∈ P, |partialV P Φ p| ≤
      Cφ * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1))) →
    ∃ Γ₀ : ℝ × ℝ → ℝ,
      ContinuousOn Γ₀ (P ∪ coneC0Minus uIn) ∧
      EqOn Γ₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < Γ₀ p) ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ Γ₀ p ∧
        Γ₀ p ≤ C₀ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ := by
  intro P hRiiC0B hRiiDvphiB
  let Q := P ∪ coneC0Minus uIn
  let γ : ℝ × ℝ → ℝ := fun p => O p / partialV P R p
  let F : ℝ × ℝ → ℝ := fun p => Real.log (γ p)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hq1 : c ^ 2 ≤ 1 := by rw [hc]; exact ((div_le_one (by positivity)).2 (by linarith))
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    refine ⟨abs_pos.mpr H.2.1.ne, ?_⟩
    rw [abs_of_neg H.2.1]
    linarith [huIn.1, H.1]
  have hrvpos (p : ℝ × ℝ) (hp : p ∈ P) : 0 < partialV P R p := by
    have hx := (hX p hp).1
    exact (by positivity : 0 < C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le
      (hRiiC0B.1 p hp).2.2.1.1
  have hγpos (p : ℝ × ℝ) (hp : p ∈ P) : 0 < γ p :=
    div_pos (hsol.2.2.2.2.2.1 p hp) (hrvpos p hp)
  have hrvC : ContDiffOn ℝ 1 (partialV P R) P :=
    (contDiffOn_partialV (n := 2) hsol.2.2.2.1 hsol.2.1).of_le (by norm_num)
  have hγC : ContDiffOn ℝ 1 γ P :=
    (hsol.2.2.1.of_le (by norm_num)).div hrvC (fun p hp => (hrvpos p hp).ne')
  have hFC : ContDiffOn ℝ 1 F P := hγC.log (fun p hp => (hγpos p hp).ne')
  obtain ⟨_, hbneg, ⟨M, hbM⟩, hstrip, _⟩ := regionIIV_strip_geometry hn hc hΛ (uIn := uIn)
  have hM : 0 < M := (abs_pos.mpr (hbneg uIn ⟨le_rfl, huIn.2⟩).ne).trans_le (hbM uIn ⟨le_rfl, huIn.2⟩)
  let S := Cφ * (M ^ ((n : ℝ) - 1) + 1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hφbound (p : ℝ × ℝ) (hp : p ∈ P) : |partialV P Φ p| ≤ S * |p.1| ^ (-(1 / 2) : ℝ) := by
    have hx := hX p hp
    have hp' := hp
    change p ∈ regionIIV n c Λ uIn at hp'
    rw [hstrip] at hp'
    have hY : |p.2| ≤ M := by
      have HH := hbM p.1 hp'.1
      rw [abs_of_neg hp'.2.2, abs_of_neg (hbneg _ hp'.1)] at *
      linarith [hp'.2.1]
    have hYP := Real.rpow_le_rpow (abs_nonneg p.2) hY (by linarith : 0 ≤ (n : ℝ) - 1)
    have hXP : |p.1| ^ (c ^ 2 + 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by positivity)
    have hXN : 1 ≤ |p.1| ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (by norm_num)
    apply (hRiiDvphiB p hp).trans
    have H₁ := mul_le_mul_of_nonneg_right hYP
      (Real.rpow_nonneg (abs_nonneg p.1) (-(1 / 2) : ℝ))
    have H₂ := mul_le_mul_of_nonneg_left (add_le_add H₁ (hXP.trans hXN)) hCφ.le
    dsimp only [S]
    convert H₂ using 1
    ring
  obtain ⟨F₀, hF₀, eF₀⟩ := regionII_extension_of_weighted_derivative hn hc hΛ hFC
    (W := fun u => |u| ^ (3 : ℕ)) (continuous_abs.pow 3).continuousOn
    (fun u hu => pow_pos (abs_pos.mpr hu.2.ne) _) (by positivity : 0 ≤ C₀ * S ^ 2) (by
      intro p hp
      have H := Ident.pDvLogGamma_fst hsol hp (hrvpos p hp).ne'
      change partialV P F p = R p * partialV P Φ p ^ 2 / partialV P R p at H
      rw [H]
      have hx := hX p hp
      apply gamma_tail_weight_bound hx.1 hx.2 hq1 (hRiiC0B.1 p hp).1.2.2.le
        (hRiiC0B.1 p hp).1.2.1 hC₀ _ (hφbound p hp)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg (abs_nonneg p.2) _)) (inv_pos.mpr hC₀).le).trans
        (hRiiC0B.1 p hp).2.2.1.1)
  obtain ⟨hΓ, eΓ, hΓpos⟩ := positiveExtension_of_log hF₀ eF₀ hγpos
  let Γ₀ : ℝ × ℝ → ℝ := fun p => Real.exp (F₀ p)
  have hXQ : ∀ p ∈ Q, 0 < |p.1| := by
    intro p hp
    rcases hp with hp | hp
    · exact (hX p hp).1
    · exact abs_pos.mpr hp.2.1.ne
  have hxC : ContinuousOn (fun p : ℝ × ℝ => |p.1|) Q := continuous_fst.abs.continuousOn
  have hxN : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (-c ^ 2)) Q :=
    hxC.rpow_const (fun p hp => Or.inl (hXQ p hp).ne')
  have hyC : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (2 * (n : ℝ) - 1)) Q :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * (n : ℝ) - 1)).comp continuous_snd.abs).continuousOn
  have hwC : ContinuousOn
      (fun p : ℝ × ℝ => (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) Q := by
    apply ((hxC.pow 2).add (hyC.mul hxN)).inv₀
    intro p hp
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hXQ p hp))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.2) _) (Real.rpow_nonneg (abs_nonneg p.1) _))).ne'
  have hlow := regionII_boundary_le hn hc hΛ (hwC.const_mul C₀⁻¹) hΓ (by
    intro p hp
    have he : Real.exp (F₀ p) = γ p := eΓ hp
    rw [he]
    exact (hRiiC0B.1 p hp).2.1.1)
  have hhigh := regionII_boundary_le hn hc hΛ hΓ (hwC.const_mul C₀) (by
    intro p hp
    have he : Real.exp (F₀ p) = γ p := eΓ hp
    rw [he]
    exact (hRiiC0B.1 p hp).2.1.2)
  exact ⟨Γ₀, hΓ, eΓ, hΓpos, fun p hp => ⟨hlow p hp, hhigh p hp⟩⟩

end CriticalCollapse.RiiOwnerB
