module

public import CriticalCollapse.Proofs.GAb1.Main
public import CriticalCollapse.Proofs.Ctr220.Cone

/-!
# GT-CT-MAIN#contraction: `𝒴¹` triangle inequality, Abel linearity, norm congruence

Elementary tools for step 4'(5): `Θ(F₁) - Θ(F₂) = 𝔄⁻¹[g]` with
`g := Δ(φ_d∘ϱ) - ΔK`, and the sum-norm triangle inequality for `‖·‖_{𝒴¹}`.
-/

@[expose] public section
namespace CriticalCollapse.Ctr220
open Set YClass GAb1 Abel

theorem supNorm_sub_le {ℓ : ℝ} {f g : ℝ → ℝ} (hf : BddAbove ((fun x => |f x|) '' Icc 0 ℓ))
    (hg : BddAbove ((fun x => |g x|) '' Icc 0 ℓ)) :
    supNorm ℓ (fun x => f x - g x) ≤ supNorm ℓ f + supNorm ℓ g := by
  refine Real.sSup_le ?_ (add_nonneg supNorm_nonneg supNorm_nonneg)
  rintro _ ⟨x, hx, rfl⟩
  have h1 : |f x| ≤ supNorm ℓ f := le_csSup hf ⟨x, hx, rfl⟩
  have h2 : |g x| ≤ supNorm ℓ g := le_csSup hg ⟨x, hx, rfl⟩
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem bddAbove_abs_image {ℓ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) :
    BddAbove ((fun x => |f x|) '' Icc 0 ℓ) ∧
      BddAbove ((fun x => |derivWithin f (Icc 0 ℓ) x|) '' Icc 0 ℓ) := by
  obtain ⟨B0, hB0⟩ := exists_bound_iteratedDerivWithin hf (j := 0) (by norm_num)
  obtain ⟨B1, hB1⟩ := exists_bound_iteratedDerivWithin hf (j := 1) le_rfl
  refine ⟨⟨B0, ?_⟩, ⟨B1, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hB0 x hx
  · rintro _ ⟨x, hx, rfl⟩
    simpa [iteratedDerivWithin_one] using hB1 x hx

theorem wSemi_sub_le {m : ℕ} {α ℓ : ℝ} {f g : ℝ → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ m f (Icc 0 ℓ)) (hg : ContDiffOn ℝ m g (Icc 0 ℓ))
    (bf : BddAbove (wSet m α ℓ f)) (bg : BddAbove (wSet m α ℓ g)) :
    BddAbove (wSet m α ℓ (fun x => f x - g x)) ∧
      wSemi m α ℓ (fun x => f x - g x) ≤ wSemi m α ℓ f + wSemi m α ℓ g := by
  have hu := uniqueDiffOn_Icc hℓ
  have hd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ℓ) :
      iteratedDerivWithin m (fun x => f x - g x) (Icc 0 ℓ) x =
        iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) x :=
    iteratedDerivWithin_sub (n := m) hx hu (hf x hx) (hg x hx)
  have hbound : ∀ q ∈ wSet m α ℓ (fun x => f x - g x), q ≤ wSemi m α ℓ f + wSemi m α ℓ g := by
    rintro q ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
    have hxm : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
    have hym : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
    rw [hd x hxm, hd y hym]
    have h1 : x ^ (1 / 2 : ℝ) * |iteratedDerivWithin m f (Icc 0 ℓ) x -
        iteratedDerivWithin m f (Icc 0 ℓ) y| / |x - y| ^ α ≤ wSemi m α ℓ f :=
      le_csSup bf ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
    have h2 : x ^ (1 / 2 : ℝ) * |iteratedDerivWithin m g (Icc 0 ℓ) x -
        iteratedDerivWithin m g (Icc 0 ℓ) y| / |x - y| ^ α ≤ wSemi m α ℓ g :=
      le_csSup bg ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
    have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hxy α
    have hxp : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have htri : |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) x -
        (iteratedDerivWithin m f (Icc 0 ℓ) y - iteratedDerivWithin m g (Icc 0 ℓ) y)| ≤
        |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y| +
        |iteratedDerivWithin m g (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) y| := by
      have := abs_sub (iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y)
        (iteratedDerivWithin m g (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) y)
      calc _ = |(iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y) -
          (iteratedDerivWithin m g (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) y)| := by
            congr 1; ring
        _ ≤ _ := this
    calc x ^ (1 / 2 : ℝ) * |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) x -
        (iteratedDerivWithin m f (Icc 0 ℓ) y - iteratedDerivWithin m g (Icc 0 ℓ) y)| / |x - y| ^ α
        ≤ x ^ (1 / 2 : ℝ) * (|iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y| +
        |iteratedDerivWithin m g (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) y|) / |x - y| ^ α := by
          gcongr
      _ = x ^ (1 / 2 : ℝ) * |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y| / |x - y| ^ α +
          x ^ (1 / 2 : ℝ) * |iteratedDerivWithin m g (Icc 0 ℓ) x - iteratedDerivWithin m g (Icc 0 ℓ) y| / |x - y| ^ α := by
          ring
      _ ≤ _ := add_le_add h1 h2
  exact ⟨⟨_, hbound⟩, Real.sSup_le hbound (add_nonneg wSemi_nonneg wSemi_nonneg)⟩

/-- The sum-norm triangle inequality in `𝒴¹`: membership of a
difference and `‖u - w‖_{𝒴¹} ≤ ‖u‖_{𝒴¹} + ‖w‖_{𝒴¹}` (sum `C¹` convention). -/
theorem memY1_sub {α ℓ : ℝ} {u w : ℝ → ℝ} (hℓ : 0 < ℓ) (hu : MemY1 α ℓ u) (hw : MemY1 α ℓ w) :
    MemY1 α ℓ (fun x => u x - w x) ∧
      sourceY1Norm α ℓ (fun x => u x - w x) ≤ sourceY1Norm α ℓ u + sourceY1Norm α ℓ w := by
  have hU := uniqueDiffOn_Icc hℓ
  have hc : ContDiffOn ℝ 1 (fun x => u x - w x) (Icc 0 ℓ) := hu.1.sub hw.1
  obtain ⟨b1, b2⟩ := bddAbove_abs_image hu.1
  obtain ⟨c1, c2⟩ := bddAbove_abs_image hw.1
  have hsem := wSemi_sub_le (m := 1) (α := α) hℓ hu.1 hw.1 hu.2 hw.2
  have hder : EqOn (derivWithin (fun x => u x - w x) (Icc 0 ℓ))
      (fun x => derivWithin u (Icc 0 ℓ) x - derivWithin w (Icc 0 ℓ) x) (Icc 0 ℓ) := by
    intro x hx
    have := derivWithin_sub (hu.1.differentiableOn one_ne_zero x hx)
      (hw.1.differentiableOn one_ne_zero x hx)
    exact this
  refine ⟨⟨hc, hsem.1⟩, ?_⟩
  unfold sourceY1Norm sourceC1Norm y1Semi
  have s0 := supNorm_sub_le b1 c1
  have s1 : supNorm ℓ (derivWithin (fun x => u x - w x) (Icc 0 ℓ)) ≤
      supNorm ℓ (derivWithin u (Icc 0 ℓ)) + supNorm ℓ (derivWithin w (Icc 0 ℓ)) := by
    have e : supNorm ℓ (derivWithin (fun x => u x - w x) (Icc 0 ℓ)) =
        supNorm ℓ (fun x => derivWithin u (Icc 0 ℓ) x - derivWithin w (Icc 0 ℓ) x) := by
      unfold supNorm
      congr 1
      exact Set.image_congr (fun x hx => by simp only [hder hx])
    rw [e]
    exact supNorm_sub_le b2 c2
  linarith [hsem.2]

/-- Linearity of the Abel inverse on `C¹([0,ℓ])` data (GT-CT-AB0 inversion formula (★)), within `[0,ℓ]`. -/
theorem abelInverse_sub {ℓ : ℝ} {f g : ℝ → ℝ} (hℓ : 0 < ℓ) (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ))
    (hg : ContDiffOn ℝ 1 g (Icc 0 ℓ)) :
    EqOn (abelInverse ℓ (fun x => f x - g x)) (fun τ => abelInverse ℓ f τ - abelInverse ℓ g τ)
      (Icc 0 ℓ) := by
  intro τ hτ
  have hder : ∀ y ∈ Icc (0 : ℝ) ℓ, derivWithin (fun x => f x - g x) (Icc 0 ℓ) y =
      derivWithin f (Icc 0 ℓ) y - derivWithin g (Icc 0 ℓ) y := fun y hy =>
    derivWithin_sub (hf.differentiableOn one_ne_zero y hy) (hg.differentiableOn one_ne_zero y hy)
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hint : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc 0 ℓ) →
      IntervalIntegrable (fun x : ℝ => derivWithin h (Icc 0 ℓ) (τ * x) *
        (1 - x) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
    intro h hh
    have hc : ContinuousOn (derivWithin h (Icc 0 ℓ)) (Icc 0 ℓ) :=
      hh.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
    exact intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hc.comp (continuousOn_const.mul continuousOn_id) hmem)
  unfold abelInverse
  have e : ∫ x in (0 : ℝ)..1, derivWithin (fun x => f x - g x) (Icc 0 ℓ) (τ * x) *
        (1 - x) ^ (-(1 / 2 : ℝ)) =
      (∫ x in (0 : ℝ)..1, derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) -
      ∫ x in (0 : ℝ)..1, derivWithin g (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_sub (hint f hf) (hint g hg)]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    simp only [hder _ (hmem x hx), sub_mul]
  rw [e]
  ring

theorem supNorm_congr {ℓ : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 ℓ)) :
    supNorm ℓ f = supNorm ℓ g := by
  unfold supNorm
  congr 1
  exact Set.image_congr (fun x hx => by simp only [h hx])

theorem holderSemi_congr {γ ℓ : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 ℓ)) :
    holderSemi γ ℓ f = holderSemi γ ℓ g := by
  unfold holderSemi holderSet
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy, by rw [h hx, h hy]⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy, by rw [h hx, h hy]⟩

/-- The sum `C^{1,β}` norm is unchanged by agreement on `[0,ℓ]`. -/
theorem sourceC1HolderNorm_congr {β ℓ : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 ℓ)) :
    sourceC1HolderNorm β ℓ f = sourceC1HolderNorm β ℓ g := by
  have hd : EqOn (derivWithin f (Icc 0 ℓ)) (derivWithin g (Icc 0 ℓ)) (Icc 0 ℓ) :=
    fun x hx => derivWithin_congr h (h hx)
  unfold sourceC1HolderNorm sourceC1Norm
  rw [supNorm_congr h, supNorm_congr hd, holderSemi_congr hd]

end CriticalCollapse.Ctr220
