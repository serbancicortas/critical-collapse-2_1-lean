module

public import CriticalCollapse.Proofs.Znorm186.ScalarJets

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph node C3X-H2: the first scalar-source
partial has value at most `24L₂³`, derived from the actual product formula. -/
theorem scalarSource_first_abs {t₀ δ L : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hδ : 0 < δ) (hL : 1 ≤ L)
    (hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRp : ∀ p ∈ deltaJ t₀ δ, loc4R t₀ δ X.1 p ≠ 0)
    (hQ0 : ∀ p ∈ deltaJ t₀ δ, |(loc4R t₀ δ X.1 p)⁻¹| ≤ 2)
    (hQ1 : ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹) p| ≤ 4*L)
    (hR1 : ∀ i : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1) p| ≤ L)
    (hR2 : ∀ i j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) p| ≤ L)
    (hφ1 : ∀ i : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i X.2.2 p| ≤ L)
    (hφ2 : ∀ i j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j X.2.2) p| ≤ L) :
    ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) j (scalarSource t₀ δ X) p| ≤ 24*L^3 := by
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  have hL0 : 0 ≤ L := by linarith
  intro j p hp
  have hprod (a b : ℝ) (ha : |a| ≤ L) (hb : |b| ≤ L) : |a*b| ≤ L^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg _) hL0]
  have hW : |-pd D true R p*pd D true X.2.2 p + pd D false R p*pd D false X.2.2 p| ≤ 2*L^2 := by
    rw [neg_mul]
    have ha := hprod _ _ (hR1 true p hp) (hφ1 true p hp)
    have hb := hprod _ _ (hR1 false p hp) (hφ1 false p hp)
    have h := abs_add_le (-pd D true R p*pd D true X.2.2 p) (pd D false R p*pd D false X.2.2 p)
    rw [neg_mul,abs_neg] at h
    linarith
  have hWj : |-pd D j (pd D true R) p*pd D true X.2.2 p -
      pd D true R p*pd D j (pd D true X.2.2) p +
      pd D j (pd D false R) p*pd D false X.2.2 p +
      pd D false R p*pd D j (pd D false X.2.2) p| ≤ 4*L^2 := by
    have ha := hprod _ _ (hR2 j true p hp) (hφ1 true p hp)
    have hb := hprod _ _ (hR1 true p hp) (hφ2 j true p hp)
    have hc := hprod _ _ (hR2 j false p hp) (hφ1 false p hp)
    have hd := hprod _ _ (hR1 false p hp) (hφ2 j false p hp)
    calc _ ≤ |-pd D j (pd D true R) p*pd D true X.2.2 p| +
        |pd D true R p*pd D j (pd D true X.2.2) p| +
        |pd D j (pd D false R) p*pd D false X.2.2 p| +
        |pd D false R p*pd D j (pd D false X.2.2) p| :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ _ := by rw [neg_mul,abs_neg]; linarith
  rw [scalarSource_partial (uniqueDiffOn_deltaJ t₀ hδ) hR hφ hRp rfl j hp]
  have hA := mul_le_mul (hQ1 j p hp) hW (abs_nonneg _) (by positivity : 0 ≤ 4*L)
  have hB := mul_le_mul (hQ0 p hp) hWj (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have h := abs_add_le (pd D j (fun p => (R p)⁻¹) p *
    (-pd D true R p*pd D true X.2.2 p + pd D false R p*pd D false X.2.2 p))
    ((R p)⁻¹ * (-pd D j (pd D true R) p*pd D true X.2.2 p -
      pd D true R p*pd D j (pd D true X.2.2) p +
      pd D j (pd D false R) p*pd D false X.2.2 p +
      pd D false R p*pd D j (pd D false X.2.2) p))
  simp only [abs_mul] at h
  nlinarith [mul_nonneg (show 0 ≤ L-1 by linarith) (sq_nonneg L)]

end CriticalCollapse.Znorm186
