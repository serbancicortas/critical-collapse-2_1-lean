module

public import CriticalCollapse.Proofs.Bnc181.Corner
public import CriticalCollapse.Model.CenterLine

/-!
BNC-04 and BNC-04p are stated for the carrier `IsDoubleNullSolution 2` on the closed domain
`K = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}` (`ξ = v`), with `Γ = centerLine = {u = v}`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc181

open Set CentreExt DoubleNull AxcK3Verified

/-- The centre trace of `K` is `[u₁, u_*]`. -/
theorem bnc04Domain_diag {u₁ uS X₂ : ℝ} (hX : uS ≤ X₂) :
    {s : ℝ | ((s, s) : ℝ × ℝ) ∈ bnc04Domain u₁ uS X₂} = Icc u₁ uS := by
  ext s
  simp only [bnc04Domain, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨h1, h2, -, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, le_rfl, h2.trans hX⟩

/-- Graph node BNC-04p, core ( with): the source
statement with the centre and edge conditions written pointwise and `r > 0` off `Γ`. -/
theorem bnc04p_core {Λ u₁ uS X₂ : ℝ} (hΛ : Λ < 0) (hu : u₁ < uS) (hX : uS < X₂)
    {a : ℝ → ℝ} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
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
      Ω₁ (uS, v) = Ω₂ (uS, v) ∧ r₁ (uS, v) = r₂ (uS, v) ∧ φ₁ (uS, v) = φ₂ (uS, v)) :
    EqOn Ω₁ Ω₂ (bnc04Domain u₁ uS X₂) ∧ EqOn r₁ r₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn φ₁ φ₂ (bnc04Domain u₁ uS X₂) := by
  set K := bnc04Domain u₁ uS X₂ with hK
  have hKu : UniqueDiffOn ℝ K := h₁.2.1
  have huS : uS ∈ Icc u₁ uS := ⟨hu.le, le_rfl⟩
  have hc : ((uS, uS) : ℝ × ℝ) ∈ K := ⟨hu.le, le_rfl, le_rfl, hX.le⟩
  -- `∂_u r = -1/2` at the vertex (tangential derivative of `r = 0` along `Γ`)
  have hB : ∀ {r Ω φ : ℝ × ℝ → ℝ}, IsDoubleNullSolution 2 Λ K Ω r φ →
      (∀ t ∈ Icc u₁ uS, r (t, t) = 0) →
      (∀ t ∈ Icc u₁ uS, partialV K r (t, t) = 1 / 2) → partialU K r (uS, uS) = -(1 / 2) := by
    intro r Ω φ hs hr hv
    have hr1 : ContDiffOn ℝ 1 r K := hs.2.2.2.1.of_le (by norm_num)
    have hrd : DifferentiableWithinAt ℝ r K (uS, uS) := hr1.differentiableOn one_ne_zero _ hc
    have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ K} uS := by
      rw [hK, bnc04Domain_diag hX.le]
      exact uniqueDiffOn_Icc hu uS huS
    have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hrd
      (fun s hs' => hr s ⟨hs'.1, hs'.2.1⟩) hdiag (hKu _ hc) hc
    rw [hv uS huS] at htan
    linarith
  -- the corner quadrant in the AXC chart
  set η₀ := min (uS - u₁) (X₂ - uS) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hT : MapsTo (cornerChart uS) (quadrant η₀) K := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have h1 : η₀ ≤ uS - u₁ := min_le_left _ _
    have h2 : η₀ ≤ X₂ - uS := min_le_right _ _
    simp only [cornerChart]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hoff : ∀ z ∈ quadrant η₀, z ≠ (0, 0) → (cornerChart uS z).1 ≠ (cornerChart uS z).2 := by
    rintro ⟨x, y⟩ ⟨⟨hx0, -⟩, ⟨hy0, -⟩⟩ hz h
    simp only [cornerChart] at h
    apply hz
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    rw [hx, hy]
  -- step 2 on the centre triangle, used for the edge `E₁`
  have hΔK : centreTriangle u₁ uS ⊆ K := fun p hp =>
    ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, hp.2.2.trans hX.le⟩
  have hΔ : UniqueDiffOn ℝ (centreTriangle u₁ uS) := uniqueDiffOn_centreTriangle hu
  have hvΔ : ∀ {r : ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 r K →
      (∀ t ∈ Icc u₁ uS, partialV K r (t, t) = 1 / 2) →
      ∀ t ∈ Icc u₁ uS, partialV (centreTriangle u₁ uS) r (t, t) = 1 / 2 := by
    intro r hr hv t ht
    have htΔ : ((t, t) : ℝ × ℝ) ∈ centreTriangle u₁ uS := ⟨ht.1, le_rfl, ht.2⟩
    rw [Model2.partialV_subset hΔK hΔ htΔ (hr.differentiableOn (by norm_num) _ (hΔK htΔ))]
    exact hv t ht
  obtain ⟨eΩ, er, eφ⟩ := bnc04_centreTriangle_eq hΛ hu
    (Model2.isDoubleNullSolution_mono h₁ hΔK hΔ) (Model2.isDoubleNullSolution_mono h₂ hΔK hΔ)
    (fun p hp hlt => hpos₁ p (hΔK hp) hlt.ne) (fun p hp hlt => hpos₂ p (hΔK hp) hlt.ne)
    hr₁ hr₂ (hvΔ h₁.2.2.2.1 hv₁) (hvΔ h₂.2.2.2.1 hv₂) hΩ₁ hΩ₂
    (fun t ht => (hφ₁ t ht).trans (hφ₂ t ht).symm)
  -- step 3: the corner quadrant
  obtain ⟨η', hη', -, hQ⟩ := bnc04_cornerAgreement hΛ hη₀pos h₁ h₂ hT (hr₁ uS huS) (hr₂ uS huS)
    (hv₁ uS huS) (hv₂ uS huS) (hB h₁ hr₁ hv₁) (hB h₂ hr₂ hv₂)
    (fun z hz hz0 => hpos₁ _ (hT hz) (hoff z hz hz0))
    (fun z hz hz0 => hpos₂ _ (hT hz) (hoff z hz hz0))
    (fun x hx => by
      have hm : cornerChart uS (x, 0) ∈ centreTriangle u₁ uS := by
        have h1 : η₀ ≤ uS - u₁ := min_le_left _ _
        simp only [cornerChart, add_zero]
        exact ⟨by linarith [hx.2], by linarith [hx.1], le_rfl⟩
      exact ⟨eΩ hm, er hm, eφ hm⟩)
    (fun y hy => by
      have h2 : η₀ ≤ X₂ - uS := min_le_right _ _
      simp only [cornerChart, sub_zero]
      exact hE _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  -- steps 2 and 4 and the assembly
  refine bnc04p_of_cornerAgreement hΛ hu hX h₁ h₂ hpos₁ hpos₂ hr₁ hr₂ hv₁ hv₂ hΩ₁ hΩ₂ hφ₁ hφ₂
    hE ⟨η', hη', fun p hp => ?_⟩
  have hz : ((uS - p.1, p.2 - uS) : ℝ × ℝ) ∈ quadrant η' :=
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hTp : cornerChart uS (uS - p.1, p.2 - uS) = p := by
    simp only [cornerChart]
    ext <;> simp
  have := hQ _ hz
  rw [hTp] at this
  exact this

/-- Graph node BNC-04p (proof map): let
`u_in ≤ u₁ < u_* < 0 < ...`, `X₂ > u_*`, and `K = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}`. Two `C²`
solutions (frozen `IsDoubleNullSolution 2`, so `Ω² > 0`) with `r > 0` on `K ∖ Γ`, the centre
conditions `r = 0`, `∂_v r = 1/2`, `Ω² = 1`, `φ = a` on `Γ` (`a ∈ C²`), and equal `(Ω², r, φ)` on
`{u_*} × [u_*, X₂]` coincide on `K`. -/
theorem bnc04p {Λ uIn u₁ uS X₂ : ℝ} (hΛ : Λ < 0) (_hin : uIn ≤ u₁) (hu : u₁ < uS)
    (_hS : uS < 0) (hX : uS < X₂) {a : ℝ → ℝ} (_ha : ContDiffOn ℝ 2 a (Icc u₁ uS))
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₂ r₂ φ₂)
    (hpos₁ : ∀ p ∈ bnc04Domain u₁ uS X₂ \ centerLine, 0 < r₁ p)
    (hpos₂ : ∀ p ∈ bnc04Domain u₁ uS X₂ \ centerLine, 0 < r₂ p)
    (hc₁ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₁ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₁ p = 1 / 2 ∧ Ω₁ p = 1 ∧ φ₁ p = a p.1)
    (hc₂ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₂ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₂ p = 1 / 2 ∧ Ω₂ p = 1 ∧ φ₂ p = a p.1)
    (hE : ∀ v ∈ Icc uS X₂,
      Ω₁ (uS, v) = Ω₂ (uS, v) ∧ r₁ (uS, v) = r₂ (uS, v) ∧ φ₁ (uS, v) = φ₂ (uS, v)) :
    EqOn Ω₁ Ω₂ (bnc04Domain u₁ uS X₂) ∧ EqOn r₁ r₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn φ₁ φ₂ (bnc04Domain u₁ uS X₂) := by
  have hΓ : ∀ t ∈ Icc u₁ uS, ((t, t) : ℝ × ℝ) ∈ bnc04Domain u₁ uS X₂ ∩ centerLine :=
    fun t ht => ⟨⟨ht.1, ht.2, le_rfl, ht.2.trans hX.le⟩, rfl⟩
  exact bnc04p_core hΛ hu hX (a := a) h₁ h₂
    (fun p hp hne => hpos₁ p ⟨hp, hne⟩) (fun p hp hne => hpos₂ p ⟨hp, hne⟩)
    (fun t ht => (hc₁ _ (hΓ t ht)).1) (fun t ht => (hc₂ _ (hΓ t ht)).1)
    (fun t ht => (hc₁ _ (hΓ t ht)).2.1) (fun t ht => (hc₂ _ (hΓ t ht)).2.1)
    (fun t ht => (hc₁ _ (hΓ t ht)).2.2.1) (fun t ht => (hc₂ _ (hΓ t ht)).2.2.1)
    (fun t ht => (hc₁ _ (hΓ t ht)).2.2.2) (fun t ht => (hc₂ _ (hΓ t ht)).2.2.2) hE

/-- Graph node BNC-04 (BN-17 in C²,, proof L.76–101): for
`u_in ≤ u₁ < u_* < 0` and `X₂ > u_*`, on `K = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}` (containing the vertex),
two `C²` solutions (frozen `IsDoubleNullSolution 2`, so `Ω² > 0`) with `∂_ξ r > 0`, the centre
conditions `r = 0`, `∂_v r = 1/2`, `Ω² = 1` and `φ = a` on `Γ` (`a` smooth), and equal
`(Ω², r, φ)` on `{u_*} × [u_*, X₂]` coincide on `K`. -/
theorem bnc04 {Λ uIn u₁ uS X₂ : ℝ} (hΛ : Λ < 0) (hin : uIn ≤ u₁) (hu : u₁ < uS)
    (hS : uS < 0) (hX : uS < X₂) {a : ℝ → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Icc u₁ uS))
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω₂ r₂ φ₂)
    (hξ₁ : ∀ p ∈ bnc04Domain u₁ uS X₂, 0 < partialV (bnc04Domain u₁ uS X₂) r₁ p)
    (hξ₂ : ∀ p ∈ bnc04Domain u₁ uS X₂, 0 < partialV (bnc04Domain u₁ uS X₂) r₂ p)
    (hc₁ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₁ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₁ p = 1 / 2 ∧ Ω₁ p = 1 ∧ φ₁ p = a p.1)
    (hc₂ : ∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r₂ p = 0 ∧
      partialV (bnc04Domain u₁ uS X₂) r₂ p = 1 / 2 ∧ Ω₂ p = 1 ∧ φ₂ p = a p.1)
    (hE : ∀ v ∈ Icc uS X₂,
      Ω₁ (uS, v) = Ω₂ (uS, v) ∧ r₁ (uS, v) = r₂ (uS, v) ∧ φ₁ (uS, v) = φ₂ (uS, v)) :
    EqOn Ω₁ Ω₂ (bnc04Domain u₁ uS X₂) ∧ EqOn r₁ r₂ (bnc04Domain u₁ uS X₂) ∧
      EqOn φ₁ φ₂ (bnc04Domain u₁ uS X₂) := by
  have hpos : ∀ {Ω r φ : ℝ × ℝ → ℝ}, IsDoubleNullSolution 2 Λ (bnc04Domain u₁ uS X₂) Ω r φ →
      (∀ p ∈ bnc04Domain u₁ uS X₂, 0 < partialV (bnc04Domain u₁ uS X₂) r p) →
      (∀ p ∈ bnc04Domain u₁ uS X₂ ∩ centerLine, r p = 0 ∧
        partialV (bnc04Domain u₁ uS X₂) r p = 1 / 2 ∧ Ω p = 1 ∧ φ p = a p.1) →
      ∀ p ∈ bnc04Domain u₁ uS X₂ \ centerLine, 0 < r p := by
    rintro Ω r φ hs hξ hc ⟨u, v⟩ ⟨⟨hu₁, huS, huv, hvX⟩, hne⟩
    have hne' : u ≠ v := hne
    have hlt : u < v := lt_of_le_of_ne huv hne'
    have hseg : ∀ s ∈ Icc u v, ((u, s) : ℝ × ℝ) ∈ bnc04Domain u₁ uS X₂ :=
      fun s hs => ⟨hu₁, huS, hs.1, hs.2.trans hvX⟩
    exact bnc04_pos_of_partialV_pos (hs.2.2.2.1.of_le (by norm_num)) hlt hseg
      (hc _ ⟨hseg u ⟨le_rfl, hlt.le⟩, rfl⟩).1 (fun s hs => hξ _ (hseg s hs))
  exact bnc04p hΛ hin hu hS hX (ha.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))) h₁ h₂
    (hpos h₁ hξ₁ hc₁) (hpos h₂ hξ₂ hc₂) hc₁ hc₂ hE

end CriticalCollapse.Bnc181
