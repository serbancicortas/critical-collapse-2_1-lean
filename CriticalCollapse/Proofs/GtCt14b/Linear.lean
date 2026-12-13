module

public import CriticalCollapse.Proofs.GtCt14b.Lower
public import CriticalCollapse.Proofs.S0R.Representation

/-!
# GT-CT-14, step 5: differences of `Φ` are the operators applied to source differences

: `ΔΦ = (D[ΔH_r], D[ΔH_ω], S[ΔN])`. Linearity of `D` and `S` on
`Δ_J` is obtained from the uniqueness clauses of GT-CT-D1 (L.311) and of the S0 problem
(`epd_uniqueness`, GT-CT-S0R), so no parametric-integral argument is needed.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b S0R SideS3

theorem pd_congr {D : Set (ℝ × ℝ)} (d : Bool) {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (pd D d f) (pd D d g) D := by
  cases d
  · exact fun _ hx => by simpa [pd] using Calc.partialV_congr h hx
  · exact fun _ hx => by simpa [pd] using Calc.partialU_congr h hx

theorem contDiffOn_pd {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) (d : Bool) {n : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f D) : ContDiffOn ℝ n (pd D d f) D := by
  cases d
  · simpa [pd] using Calc.contDiffOn_partialV hu hf
  · simpa [pd] using Calc.contDiffOn_partialU hu hf

theorem pd_sub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) (d : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D) :
    EqOn (pd D d (fun q => f q - g q)) (fun q => pd D d f q - pd D d g q) D := by
  cases d
  · exact fun _ hx => by simpa [pd] using partialV_sub hu hf hg hx
  · exact fun _ hx => by simpa [pd] using partialU_sub hu hf hg hx

theorem pd2_sub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) (d₁ d₂ : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D) :
    EqOn (pd D d₁ (pd D d₂ (fun q => f q - g q)))
      (fun q => pd D d₁ (pd D d₂ f) q - pd D d₁ (pd D d₂ g) q) D := by
  intro p hp
  rw [pd_congr d₁ (pd_sub hu d₂ (hf.differentiableOn two_ne_zero)
    (hg.differentiableOn two_ne_zero)) hp]
  exact pd_sub hu d₁ ((contDiffOn_pd hu d₂ (n := 1) hf).differentiableOn one_ne_zero)
    ((contDiffOn_pd hu d₂ (n := 1) hg).differentiableOn one_ne_zero) hp

/-- Linearity of `D` on `Δ_J` for `C¹` sources (GT-CT-D1 uniqueness). -/
theorem sideD_sub {t₀ δ : ℝ} (hδ : 0 < δ) {H₁ H₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 1 H₁ (deltaJ t₀ δ)) (h₂ : ContDiffOn ℝ 1 H₂ (deltaJ t₀ δ)) :
    EqOn (fun q => sideD H₁ q - sideD H₂ q) (sideD (fun q => H₁ q - H₂ q)) (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨c₁, w₁, z₁, -, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast h₁)
  obtain ⟨c₂, w₂, z₂, -, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast h₂)
  obtain ⟨-, -, -, huniq, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast h₁.sub h₂)
  have c₁' : ContDiffOn ℝ 2 (sideD H₁) (deltaJ t₀ δ) := by exact_mod_cast c₁
  have c₂' : ContDiffOn ℝ 2 (sideD H₂) (deltaJ t₀ δ) := by exact_mod_cast c₂
  refine huniq _ (c₁'.sub c₂') (fun p hp => ?_) (fun t ht => ?_)
  · rw [show sideTriangle t₀ δ = deltaJ t₀ δ from rfl]
    have e1 := pd2_sub hu true true c₁' c₂' hp
    have e2 := pd2_sub hu false false c₁' c₂' hp
    simp only [pd, ite_true, Bool.false_eq_true, ite_false] at e1 e2
    rw [e1, e2]
    have a₁ : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (sideD H₁)) p -
        partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (sideD H₁)) p = H₁ p := w₁ p hp
    have a₂ : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (sideD H₂)) p -
        partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (sideD H₂)) p = H₂ p := w₂ p hp
    linarith
  · refine ⟨by simp [(z₁ t ht).1, (z₂ t ht).1], ?_⟩
    rw [show sideTriangle t₀ δ = deltaJ t₀ δ from rfl]
    rw [partialU_sub hu (c₁'.differentiableOn two_ne_zero) (c₂'.differentiableOn two_ne_zero) ht]
    have a₁ : partialU (deltaJ t₀ δ) (sideD H₁) (0, t) = 0 := (z₁ t ht).2
    have a₂ : partialU (deltaJ t₀ δ) (sideD H₂) (0, t) = 0 := (z₂ t ht).2
    show _ - _ = _
    rw [a₁, a₂, sub_self]

theorem flatL0_sub {t₀ δ : ℝ} (hδ : 0 < δ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ)) (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    flatL0 (deltaJ t₀ δ) (fun q => f q - g q) p =
      flatL0 (deltaJ t₀ δ) f p - flatL0 (deltaJ t₀ δ) g p := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have e1 := pd2_sub hu true true hf hg hp
  have e2 := pd2_sub hu false false hf hg hp
  have e0 := partialU_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero) hp
  simp only [pd, ite_true, Bool.false_eq_true, ite_false] at e1 e2
  simp only [flatL0]
  split_ifs
  · rw [e1, e2]; ring
  · rw [e1, e2, e0]; ring

/-- Linearity of `S` on `Δ_J` for `C¹` sources (S0 uniqueness, `epd_uniqueness`). -/
theorem sideS_sub {t₀ δ : ℝ} (hδ : 0 < δ) {g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 1 g₁ (deltaJ t₀ δ)) (h₂ : ContDiffOn ℝ 1 g₂ (deltaJ t₀ δ)) :
    EqOn (fun q => sideS g₁ q - sideS g₂ q) (sideS (fun q => g₁ q - g₂ q)) (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨c₁, -, z₁⟩ := gtCtS0_epd_positiveWidth hδ h₁
  obtain ⟨c₂, -, z₂⟩ := gtCtS0_epd_positiveWidth hδ h₂
  obtain ⟨c₃, -, z₃⟩ := gtCtS0_epd_positiveWidth hδ (h₁.sub h₂)
  have c₁' : ContDiffOn ℝ 2 (sideS g₁) (deltaJ t₀ δ) := c₁
  have c₂' : ContDiffOn ℝ 2 (sideS g₂) (deltaJ t₀ δ) := c₂
  refine epd_uniqueness hδ (c₁'.sub c₂') c₃ (fun t ht => ?_) (fun t ht => ⟨(z₃ t ht).1,
    (z₃ t ht).2.1⟩) (fun p hp => ?_)
  · refine ⟨by simp [(z₁ t ht).1, (z₂ t ht).1], ?_⟩
    rw [show sideTriangle t₀ δ = deltaJ t₀ δ from rfl]
    rw [partialU_sub hu (c₁'.differentiableOn two_ne_zero) (c₂'.differentiableOn two_ne_zero) ht]
    have a₁ : partialU (deltaJ t₀ δ) (sideS g₁) (0, t) = 0 := (z₁ t ht).2.1
    have a₂ : partialU (deltaJ t₀ δ) (sideS g₂) (0, t) = 0 := (z₂ t ht).2.1
    show _ - _ = _
    rw [a₁, a₂, sub_self]
  · change flatL0 (deltaJ t₀ δ) (fun q => sideS g₁ q - sideS g₂ q) p =
      flatL0 (deltaJ t₀ δ) (sideS (fun q => g₁ q - g₂ q)) p
    have a₁ : flatL0 (deltaJ t₀ δ) (sideS g₁) p = g₁ p := flatL0_sideS hδ h₁ hp
    have a₂ : flatL0 (deltaJ t₀ δ) (sideS g₂) p = g₂ p := flatL0_sideS hδ h₂ hp
    have a₃ : flatL0 (deltaJ t₀ δ) (sideS (fun q => g₁ q - g₂ q)) p = g₁ p - g₂ p :=
      flatL0_sideS hδ (h₁.sub h₂) hp
    rw [flatL0_sub hδ c₁' c₂' hp, a₁, a₂, a₃]

end CriticalCollapse.GtCt14
