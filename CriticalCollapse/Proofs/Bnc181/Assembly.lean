module

public import CriticalCollapse.Proofs.Bnc181.CentreRect

/-!
Reduction of BNC-04 and BNC-04p to step 3 (the corner quadrant).

Given agreement on some corner box `[u_*-η, u_*] × [u_*, u_*+η]`, steps 1, 2 and 4 of the proof
map for BNC-04p (L.76–97) are carried out here and yield equality on all of `K`.
The corner agreement itself (GT-AXC step 5, formalized as `AxcC1F.gtAxcC1Solution_uniqueness`) is not derived here: the transfer of the
double-null solutions to the `AxcGeo2.C1Class` carrier is the remaining obligation.
-/

@[expose] public section

namespace CriticalCollapse.Bnc181

open Set CentreExt DoubleNull

/-- The source domain `K = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}` of BNC-04 and
BNC-04p, in double-null coordinates `(u, ξ) = (u, v)`. -/
def bnc04Domain (u₁ uS X₂ : ℝ) : Set (ℝ × ℝ) :=
  {p | u₁ ≤ p.1 ∧ p.1 ≤ uS ∧ p.1 ≤ p.2 ∧ p.2 ≤ X₂}

/-- Graph node BNC-04p, steps 1, 2, 4 and the final assembly: two `C²` double-null solutions on `K` with `r > 0` off `Γ`, the centre
conditions `r = 0`, `∂_v r = 1/2`, `Ω² = 1`, `φ = a` on `Γ`, and equal `(Ω², r, φ)` on
`{u_*} × [u_*, X₂]`, which also agree on some corner box `[u_*-η, u_*] × [u_*, u_*+η]`,
coincide on `K`. (Reduction lemma: the corner agreement is step 3 of the source proof.) -/
theorem bnc04p_of_cornerAgreement {Λ u₁ uS X₂ : ℝ} (hΛ : Λ < 0) (hu : u₁ < uS)
    (hX : uS < X₂) {a : ℝ → ℝ} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₂ r₂ φ₂)
    (hpos₁ : ∀ p ∈ bnc04Domain u₁ uS X₂, p.1 ≠ p.2 → 0 < r₁ p)
    (hpos₂ : ∀ p ∈ bnc04Domain u₁ uS X₂, p.1 ≠ p.2 → 0 < r₂ p)
    (hr₁ : ∀ t ∈ Icc u₁ uS, r₁ (t, t) = 0) (hr₂ : ∀ t ∈ Icc u₁ uS, r₂ (t, t) = 0)
    (hv₁ : ∀ t ∈ Icc u₁ uS, partialV (bnc04Domain u₁ uS X₂) r₁ (t, t) = 1 / 2)
    (hv₂ : ∀ t ∈ Icc u₁ uS, partialV (bnc04Domain u₁ uS X₂) r₂ (t, t) = 1 / 2)
    (hΩ₁ : ∀ t ∈ Icc u₁ uS, Ω₁ (t, t) = 1) (hΩ₂ : ∀ t ∈ Icc u₁ uS, Ω₂ (t, t) = 1)
    (hφ₁ : ∀ t ∈ Icc u₁ uS, φ₁ (t, t) = a t) (hφ₂ : ∀ t ∈ Icc u₁ uS, φ₂ (t, t) = a t)
    (hE : ∀ v ∈ Icc uS X₂,
      Ω₁ (uS, v) = Ω₂ (uS, v) ∧ r₁ (uS, v) = r₂ (uS, v) ∧ φ₁ (uS, v) = φ₂ (uS, v))
    (hcorner : ∃ η > 0, ∀ p ∈ Icc (uS - η) uS ×ˢ Icc uS (uS + η),
      Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p) :
    EqOn Ω₁ Ω₂ (bnc04Domain u₁ uS X₂) ∧ EqOn r₁ r₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn φ₁ φ₂ (bnc04Domain u₁ uS X₂) := by
  set K := bnc04Domain u₁ uS X₂ with hK
  obtain ⟨η₀, hη₀, hC₀⟩ := hcorner
  set η := min η₀ (min ((uS - u₁) / 2) ((X₂ - uS) / 2)) with hηdef
  have hη : 0 < η := lt_min hη₀ (lt_min (by linarith) (by linarith))
  have hηle : η ≤ η₀ := min_le_left _ _
  have hη1 : η ≤ (uS - u₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (X₂ - uS) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- corner agreement on the smaller box
  have hC : ∀ p ∈ Icc (uS - η) uS ×ˢ Icc uS (uS + η),
      Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
    intro p hp
    exact hC₀ p ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  -- step 2: the centre triangle
  have hΔK : centreTriangle u₁ uS ⊆ K := fun p hp =>
    ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2.trans hX.le⟩
  have hΔ : UniqueDiffOn ℝ (centreTriangle u₁ uS) := uniqueDiffOn_centreTriangle hu
  have hs₁ := Model2.isDoubleNullSolution_mono h₁ hΔK hΔ
  have hs₂ := Model2.isDoubleNullSolution_mono h₂ hΔK hΔ
  have hvΔ : ∀ {r : ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 r K →
      (∀ t ∈ Icc u₁ uS, partialV K r (t, t) = 1 / 2) →
      ∀ t ∈ Icc u₁ uS, partialV (centreTriangle u₁ uS) r (t, t) = 1 / 2 := by
    intro r hr hv t ht
    have htΔ : ((t, t) : ℝ × ℝ) ∈ centreTriangle u₁ uS := ⟨ht.1, le_rfl, ht.2⟩
    rw [Model2.partialV_subset hΔK hΔ htΔ
      (hr.differentiableOn (by norm_num) _ (hΔK htΔ))]
    exact hv t ht
  have hposΔ : ∀ {r : ℝ × ℝ → ℝ}, (∀ p ∈ K, p.1 ≠ p.2 → 0 < r p) →
      ∀ p ∈ centreTriangle u₁ uS, p.1 < p.2 → 0 < r p :=
    fun hp p hpΔ hlt => hp p (hΔK hpΔ) hlt.ne
  obtain ⟨eΩ, er, eφ⟩ := bnc04_centreTriangle_eq hΛ hu hs₁ hs₂ (hposΔ hpos₁) (hposΔ hpos₂)
    hr₁ hr₂ (hvΔ h₁.2.2.2.1 hv₁) (hvΔ h₂.2.2.2.1 hv₂) hΩ₁ hΩ₂
    (fun t ht => (hφ₁ t ht).trans (hφ₂ t ht).symm)
  have hT : ∀ p ∈ centreTriangle u₁ uS, Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p :=
    fun p hp => ⟨eΩ hp, er hp, eφ hp⟩
  -- step 4, first rectangle [uS-η, uS] × [uS+η, X₂]
  have hR1eq : uIcc uS (uS - η) ×ˢ uIcc (uS + η) X₂ = Icc (uS - η) uS ×ˢ Icc (uS + η) X₂ := by
    rw [uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
  have hR1 : ∀ p ∈ Icc (uS - η) uS ×ˢ Icc (uS + η) X₂,
      Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
    have hsub : Icc (uS - η) uS ×ˢ Icc (uS + η) X₂ ⊆ K := fun p hp =>
      ⟨by linarith [hp.1.1], hp.1.2, by linarith [hp.1.2, hp.2.1], hp.2.2⟩
    have hoff : ∀ p ∈ Icc (uS - η) uS ×ˢ Icc (uS + η) X₂, p.1 ≠ p.2 := fun p hp => by
      have := hp.1.2; have := hp.2.1; intro h; linarith
    rw [← hR1eq]
    refine bnc04_rectangle_eq (by linarith) (by linarith) h₁ h₂ (hR1eq ▸ hsub)
      (fun p hp => hpos₁ p (hsub (hR1eq ▸ hp)) (hoff p (hR1eq ▸ hp)))
      (fun p hp => hpos₂ p (hsub (hR1eq ▸ hp)) (hoff p (hR1eq ▸ hp))) ?_ ?_
    · intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      exact hE v ⟨by linarith [hv.1], hv.2⟩
    · intro u hu'
      rw [uIcc_of_ge (by linarith)] at hu'
      exact hC _ ⟨hu', ⟨by linarith, le_rfl⟩⟩
  -- step 4, second rectangle [u₁, uS-η] × [uS, X₂]
  have hR2eq : uIcc (uS - η) u₁ ×ˢ uIcc uS X₂ = Icc u₁ (uS - η) ×ˢ Icc uS X₂ := by
    rw [uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
  have hR2 : ∀ p ∈ Icc u₁ (uS - η) ×ˢ Icc uS X₂,
      Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
    have hsub : Icc u₁ (uS - η) ×ˢ Icc uS X₂ ⊆ K := fun p hp =>
      ⟨hp.1.1, by linarith [hp.1.2], by linarith [hp.1.2, hp.2.1], hp.2.2⟩
    have hoff : ∀ p ∈ Icc u₁ (uS - η) ×ˢ Icc uS X₂, p.1 ≠ p.2 := fun p hp => by
      have := hp.1.2; have := hp.2.1; intro h; linarith
    rw [← hR2eq]
    refine bnc04_rectangle_eq (by linarith) (by linarith) h₁ h₂ (hR2eq ▸ hsub)
      (fun p hp => hpos₁ p (hsub (hR2eq ▸ hp)) (hoff p (hR2eq ▸ hp)))
      (fun p hp => hpos₂ p (hsub (hR2eq ▸ hp)) (hoff p (hR2eq ▸ hp))) ?_ ?_
    · intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      by_cases hvη : v ≤ uS + η
      · exact hC _ ⟨⟨le_rfl, by linarith⟩, ⟨hv.1, hvη⟩⟩
      · exact hR1 _ ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, hv.2⟩⟩
    · intro u hu'
      rw [uIcc_of_ge (by linarith)] at hu'
      exact hT _ ⟨hu'.1, by linarith [hu'.2], le_rfl⟩
  -- assembly on K
  have hall : ∀ p ∈ K, Ω₁ p = Ω₂ p ∧ r₁ p = r₂ p ∧ φ₁ p = φ₂ p := by
    rintro ⟨u, v⟩ ⟨hu₁, huS, huv, hvX⟩
    by_cases hvS : v ≤ uS
    · exact hT _ ⟨hu₁, huv, hvS⟩
    · rw [not_le] at hvS
      by_cases huη : uS - η ≤ u
      · by_cases hvη : v ≤ uS + η
        · exact hC _ ⟨⟨huη, huS⟩, ⟨hvS.le, hvη⟩⟩
        · rw [not_le] at hvη
          exact hR1 _ ⟨⟨huη, huS⟩, ⟨hvη.le, hvX⟩⟩
      · rw [not_le] at huη
        exact hR2 _ ⟨⟨hu₁, huη.le⟩, ⟨hvS.le, hvX⟩⟩
  exact ⟨fun p hp => (hall p hp).1, fun p hp => (hall p hp).2.1, fun p hp => (hall p hp).2.2⟩

end CriticalCollapse.Bnc181
