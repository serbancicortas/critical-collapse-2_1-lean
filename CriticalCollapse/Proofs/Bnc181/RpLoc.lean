module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Bnc177.Geometry

/-!
Uniqueness for the mixed corner problem (BNC09-Rp-LOC#uniqueness).
The problem is posed on `K_η = {u_ε-η ≤ u ≤ u_ε, u ≤ v ≤ u_ε+η}`
(`bnc04Domain (u_ε-η) u_ε (u_ε+η)`), the union of the left triangle `Δ(u_ε-η, u_ε)` and the
quadrant `Q_η = [u_ε-η, u_ε] × [u_ε, u_ε+η]`, with fields `(r, ω, φ)`, `ω = log Ω²`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc181

open Set CentreExt DoubleNull AxcC1F AxcEU AxcK3Verified AxcLip

/-- Step 3 core (CTMAIN-ORDER §B.5, AXC-U): two `C1Class` solutions in the AXC chart whose
underlying fields have `r₁ ∈ C²`, `ω₁, φ₁, φ₂ ∈ C¹` on a domain `K ⊇ T(Q_η)`, with
`r₁ = 0`, `∂_v r₁ = 1/2`, `∂_u r₁ = -1/2` at the vertex, and equal `(ω, r, φ)` on both edges,
coincide on a smaller corner quadrant (landed `AxcC1F.gtAxcC1Solution_uniqueness`). -/
theorem cornerAgreement_of_c1Class {Λ uS η : ℝ} {K : Set (ℝ × ℝ)}
    {r₁ ω₁ φ₁ r₂ ω₂ φ₂ : ℝ × ℝ → ℝ} (hη : 0 < η)
    (hT : MapsTo (cornerChart uS) (quadrant η) K)
    (hr₁2 : ContDiffOn ℝ 2 r₁ K) (hω₁ : ContDiffOn ℝ 1 ω₁ K)
    (hφc₁ : ContDiffOn ℝ 1 φ₁ K) (hφc₂ : ContDiffOn ℝ 1 φ₂ K)
    (X₁ X₂ : AxcGeo2.C1Class η Λ)
    (hXr₁ : X₁.r = r₁ ∘ cornerChart uS) (hXω₁ : X₁.ω = ω₁ ∘ cornerChart uS)
    (hXφ₁ : X₁.φ = φ₁ ∘ cornerChart uS)
    (hXr₂ : X₂.r = r₂ ∘ cornerChart uS) (hXω₂ : X₂.ω = ω₂ ∘ cornerChart uS)
    (hXφ₂ : X₂.φ = φ₂ ∘ cornerChart uS)
    (hr0₁ : r₁ (uS, uS) = 0) (hA₁ : partialV K r₁ (uS, uS) = 1 / 2)
    (hB₁ : partialU K r₁ (uS, uS) = -(1 / 2))
    (hE₁ : ∀ x ∈ Icc 0 η, ω₁ (cornerChart uS (x, 0)) = ω₂ (cornerChart uS (x, 0)) ∧
      r₁ (cornerChart uS (x, 0)) = r₂ (cornerChart uS (x, 0)) ∧
      φ₁ (cornerChart uS (x, 0)) = φ₂ (cornerChart uS (x, 0)))
    (hE₂ : ∀ y ∈ Icc 0 η, ω₁ (cornerChart uS (0, y)) = ω₂ (cornerChart uS (0, y)) ∧
      r₁ (cornerChart uS (0, y)) = r₂ (cornerChart uS (0, y)) ∧
      φ₁ (cornerChart uS (0, y)) = φ₂ (cornerChart uS (0, y))) :
    ∃ η' > 0, η' ≤ η ∧ ∀ z ∈ quadrant η',
      ω₁ (cornerChart uS z) = ω₂ (cornerChart uS z) ∧
      r₁ (cornerChart uS z) = r₂ (cornerChart uS z) ∧
      φ₁ (cornerChart uS z) = φ₂ (cornerChart uS z) := by
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) η) := uniqueDiffOn_Icc hη
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη.le⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ quadrant η := ⟨h0I, h0I⟩
  set T := cornerChart uS with hTdef
  -- edge curves
  have hcx : ContDiff ℝ 3 (fun x : ℝ => T (x, 0)) := by
    simp only [hTdef, cornerChart]; fun_prop
  have hcy : ContDiff ℝ 3 (fun y : ℝ => T (0, y)) := by
    simp only [hTdef, cornerChart]; fun_prop
  have hmx : MapsTo (fun x : ℝ => T (x, 0)) (Icc 0 η) K := fun x hx => hT ⟨hx, h0I⟩
  have hmy : MapsTo (fun y : ℝ => T (0, y)) (Icc 0 η) K := fun y hy => hT ⟨h0I, hy⟩
  have hedx : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, n ≤ 3 → ContDiffOn ℝ n f K →
      ContDiffOn ℝ n (fun x => f (T (x, 0))) (Icc 0 η) := fun hn hf =>
    hf.comp (hcx.of_le (by exact_mod_cast hn)).contDiffOn hmx
  have hedy : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, n ≤ 3 → ContDiffOn ℝ n f K →
      ContDiffOn ℝ n (fun y => f (T (0, y))) (Icc 0 η) := fun hn hf =>
    hf.comp (hcy.of_le (by exact_mod_cast hn)).contDiffOn hmy
  -- pulled-back fields are C¹ on the quadrant
  have hQd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f K → ∀ z ∈ quadrant η,
      DifferentiableWithinAt ℝ (f ∘ T) (quadrant η) z := fun hf z hz =>
    ((hf.comp (((contDiff_cornerChart uS).of_le (by norm_num)).contDiffOn) hT).differentiableOn
      one_ne_zero) z hz
  -- the tangential derivatives along the edges
  have hdx : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f K → ∀ x ∈ Icc 0 η,
      derivWithin (fun t => f (T (t, 0))) (Icc 0 η) x = partialU (quadrant η) (f ∘ T) (x, 0) :=
    fun hf x hx => (hasDerivWithinAt_edge_x hη.le (hQd hf (x, 0) ⟨hx, h0I⟩)).derivWithin (hI x hx)
  have hdy : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f K → ∀ y ∈ Icc 0 η,
      derivWithin (fun t => f (T (0, t))) (Icc 0 η) y = partialV (quadrant η) (f ∘ T) (0, y) :=
    fun hf y hy => (hasDerivWithinAt_edge_y hη.le (hQd hf (0, y) ⟨h0I, hy⟩)).derivWithin (hI y hy)
  -- bounds by compactness
  have hbd : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 η) → ∃ C, ∀ x ∈ Icc 0 η, |f x| ≤ C := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact ⟨C, fun x hx => by simpa only [Real.norm_eq_abs] using hC x hx⟩
  have hd2 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 2 g (Icc 0 η) →
      ContinuousOn (derivWithin (derivWithin g (Icc 0 η)) (Icc 0 η)) (Icc 0 η) := fun hg =>
    ((hg.derivWithin hI (m := 1) (by norm_num)).derivWithin hI (m := 0) (by norm_num)).continuousOn
  have hd1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Icc 0 η) →
      ContinuousOn (derivWithin g (Icc 0 η)) (Icc 0 η) := fun hg =>
    (hg.derivWithin hI (m := 0) (by norm_num)).continuousOn
  let e : Edges := ⟨fun x => r₁ (T (x, 0)), fun y => r₁ (T (0, y)),
    fun x => ω₁ (T (x, 0)), fun y => ω₁ (T (0, y)),
    fun x => AxcGeo2.scalarP η (φ₁ ∘ T) (x, 0), fun y => AxcGeo2.scalarQ η (φ₁ ∘ T) (0, y)⟩
  obtain ⟨C₁, hC₁⟩ := hbd (hd2 (hedx (n := 2) (by norm_num) hr₁2))
  obtain ⟨C₂, hC₂⟩ := hbd (hd2 (hedy (n := 2) (by norm_num) hr₁2))
  obtain ⟨C₃, hC₃⟩ := hbd (hedx (n := 1) (by norm_num) hω₁).continuousOn
  obtain ⟨C₄, hC₄⟩ := hbd (hedy (n := 1) (by norm_num) hω₁).continuousOn
  obtain ⟨C₅, hC₅⟩ := hbd (hd1 (hedx (n := 1) (by norm_num) hφc₁))
  obtain ⟨C₆, hC₆⟩ := hbd (hd1 (hedy (n := 1) (by norm_num) hφc₁))
  set E₀ := 1 + |C₁| + |C₂| + |C₃| + |C₄| + |C₅| + |C₆| with hE₀
  have hle : ∀ {C c : ℝ}, c ≤ C → C = C₁ ∨ C = C₂ ∨ C = C₃ ∨ C = C₄ ∨ C = C₅ ∨ C = C₆ →
      c ≤ E₀ := by
    intro C c hc hC
    have := abs_nonneg C₁; have := abs_nonneg C₂; have := abs_nonneg C₃
    have := abs_nonneg C₄; have := abs_nonneg C₅; have := abs_nonneg C₆
    rcases hC with h | h | h | h | h | h <;> rw [h] at hc <;>
      linarith [le_abs_self C₁, le_abs_self C₂, le_abs_self C₃, le_abs_self C₄,
        le_abs_self C₅, le_abs_self C₆]
  have hpx : ∀ x ∈ Icc 0 η, e.p₁ x = -derivWithin (fun t => φ₁ (T (t, 0))) (Icc 0 η) x :=
    fun x hx => by
      change AxcGeo2.scalarP η (φ₁ ∘ T) (x, 0) = _
      rw [hdx hφc₁ x hx]; rfl
  have hqy : ∀ y ∈ Icc 0 η, e.q₂ y = derivWithin (fun t => φ₁ (T (0, t))) (Icc 0 η) y :=
    fun y hy => by
      change AxcGeo2.scalarQ η (φ₁ ∘ T) (0, y) = _
      rw [hdy hφc₁ y hy]; rfl
  have he : HasEdgeData e η (1 / 2) (1 / 2) E₀ := by
    refine ⟨hη, by norm_num, by norm_num, ?_, hedx (n := 2) (by norm_num) hr₁2,
      hedy (n := 2) (by norm_num) hr₁2, hedx (n := 1) (by norm_num) hω₁,
      hedy (n := 1) (by norm_num) hω₁, ?_, ?_, rfl, ?_, ?_,
      fun x hx => hle (hC₁ x hx) (Or.inl rfl), fun y hy => hle (hC₂ y hy) (Or.inr (Or.inl rfl)),
      fun x hx => hle (hC₃ x hx) (Or.inr (Or.inr (Or.inl rfl))),
      fun y hy => hle (hC₄ y hy) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_, ?_, ?_⟩
    · have := abs_nonneg C₁; have := abs_nonneg C₂; have := abs_nonneg C₃
      have := abs_nonneg C₄; have := abs_nonneg C₅; have := abs_nonneg C₆
      linarith
    · change r₁ (T (0, 0)) = 0
      rw [hTdef, cornerChart_zero]; exact hr0₁
    · change r₁ (T (0, 0)) = 0
      rw [hTdef, cornerChart_zero]; exact hr0₁
    · change derivWithin (fun t => r₁ (T (t, 0))) (Icc 0 η) 0 = 1 / 2
      rw [hdx (hr₁2.of_le (by norm_num)) 0 h0I, (partials_cornerChart hη hT h0
        (hr₁2.differentiableOn (by norm_num) _ (hT h0))).1, cornerChart_zero, hB₁]
      norm_num
    · change derivWithin (fun t => r₁ (T (0, t))) (Icc 0 η) 0 = 1 / 2
      rw [hdy (hr₁2.of_le (by norm_num)) 0 h0I, (partials_cornerChart hη hT h0
        (hr₁2.differentiableOn (by norm_num) _ (hT h0))).2, cornerChart_zero, hA₁]
    · intro x hx
      rw [hpx x hx, abs_neg]
      exact hle (hC₅ x hx) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · intro y hy
      rw [hqy y hy]
      exact hle (hC₆ y hy) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact ⟨fun t => φ₁ (T (t, 0)), fun t => φ₁ (T (0, t)),
        hedx (n := 1) (by norm_num) hφc₁,
        hedy (n := 1) (by norm_num) hφc₁, rfl, hpx, hqy⟩
  -- the two solutions have the edge data `e`
  have hXE₁ : HasIFEdges η e X₁.r X₁.ω X₁.φ := by
    rw [hXr₁, hXω₁, hXφ₁]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hXE₂ : HasIFEdges η e X₂.r X₂.ω X₂.φ := by
    rw [hXr₂, hXω₂, hXφ₂]
    refine ⟨fun x hx => ((hE₁ x hx).2.1).symm, fun y hy => ((hE₂ y hy).2.1).symm,
      fun x hx => by
        show ω₂ (T (x, 0)) = ω₁ (T (x, 0))
        rw [(hE₁ x hx).1],
      fun y hy => by
        show ω₂ (T (0, y)) = ω₁ (T (0, y))
        rw [(hE₂ y hy).1], ?_, ?_⟩
    · intro x hx
      change -partialU (quadrant η) (φ₂ ∘ T) (x, 0) = -partialU (quadrant η) (φ₁ ∘ T) (x, 0)
      congr 1
      refine (hI x hx).eq_deriv _ (hasDerivWithinAt_edge_x hη.le (hQd hφc₂ (x, 0) ⟨hx, h0I⟩))
        ((hasDerivWithinAt_edge_x hη.le (hQd hφc₁ (x, 0) ⟨hx, h0I⟩)).congr_of_mem
          (fun t ht => ?_) hx)
      exact ((hE₁ t ht).2.2).symm
    · intro y hy
      change partialV (quadrant η) (φ₂ ∘ T) (0, y) = partialV (quadrant η) (φ₁ ∘ T) (0, y)
      refine (hI y hy).eq_deriv _ (hasDerivWithinAt_edge_y hη.le (hQd hφc₂ (0, y) ⟨h0I, hy⟩))
        ((hasDerivWithinAt_edge_y hη.le (hQd hφc₁ (0, y) ⟨h0I, hy⟩)).congr_of_mem
          (fun t ht => ?_) hy)
      exact ((hE₂ t ht).2.2).symm
  have hφE : ∀ y ∈ Icc 0 η, X₁.φ (0, y) = X₂.φ (0, y) := by
    intro y hy
    rw [hXφ₁, hXφ₂]
    exact (hE₂ y hy).2.2
  obtain ⟨hcut, hall⟩ := gtAxcC1Solution_uniqueness he X₁ X₂ le_rfl hXE₁ hXE₂ hφE
  refine ⟨min η (comparisonCutoff (1 / 2) (1 / 2) E₀ X₁ X₂), lt_min hη hcut, min_le_left _ _,
    fun z hz => ?_⟩
  obtain ⟨er, eω, eφ⟩ := hall _ le_rfl
  have hr := er hz
  have hω := eω hz
  have hφ := eφ hz
  rw [hXr₁, hXr₂] at hr
  rw [hXω₁, hXω₂] at hω
  rw [hXφ₁, hXφ₂] at hφ
  simp only [Function.comp_apply] at hr hω hφ
  exact ⟨hω, hr, hφ⟩

/-- `u`-slice derivative within a set `S` containing the slice. -/
theorem hasDerivWithinAt_slice_u {S : Set (ℝ × ℝ)} {I : Set ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableWithinAt ℝ F S p) (hI : MapsTo (fun s => ((s, p.2) : ℝ × ℝ)) I S) :
    HasDerivWithinAt (fun s => F (s, p.2)) (partialU S F p) I p.1 := by
  have hγ : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hγ.hasDerivWithinAt hI

/-- `v`-slice derivative within a set `S` containing the slice. -/
theorem hasDerivWithinAt_slice_v {S : Set (ℝ × ℝ)} {I : Set ℝ} {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableWithinAt ℝ F S p) (hI : MapsTo (fun t => ((p.1, t) : ℝ × ℝ)) I S) :
    HasDerivWithinAt (fun t => F (p.1, t)) (partialV S F p) I p.2 := by
  have hγ : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hγ.hasDerivWithinAt hI

/-- The quadrant `Q_η(ε) = [u_ε-η, u_ε] × [u_ε, u_ε+η]`, with vertex
`c = (u_ε, u_ε)`. -/
def bnc09Quadrant (uS η : ℝ) : Set (ℝ × ℝ) := Icc (uS - η) uS ×ˢ Icc uS (uS + η)

/-- The quadrant part of the uniqueness class of BNC09-R'-LOC ( and L.302:
"φ, ω ∈ C¹, r ∈ C², r > 0 off c on Q"), for a solution `(r, ω, φ)` (`ω = log Ω²`) of the
system (W-r), (W-ω), (W-φ) (arXiv v1 L.825–827) in the GT-17 convention (review C-3 of
CTMAIN-ORDER: `∂_v (∂_u X)` exists, within `Q`), the scalar equation off `c` where `r > 0`. -/
def bnc09QuadrantClass (Λ uS η : ℝ) (r ω φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 r (bnc09Quadrant uS η) ∧ ContDiffOn ℝ 1 ω (bnc09Quadrant uS η) ∧
    ContDiffOn ℝ 1 φ (bnc09Quadrant uS η) ∧
    (∀ p ∈ bnc09Quadrant uS η, p ≠ (uS, uS) → 0 < r p) ∧
    (∀ p ∈ bnc09Quadrant uS η,
      HasDerivWithinAt (fun t => partialU (bnc09Quadrant uS η) r (p.1, t))
        (Λ / 2 * Real.exp (ω p) * r p) (Icc uS (uS + η)) p.2) ∧
    (∀ p ∈ bnc09Quadrant uS η,
      HasDerivWithinAt (fun t => partialU (bnc09Quadrant uS η) ω (p.1, t))
        (-(partialU (bnc09Quadrant uS η) φ p * partialV (bnc09Quadrant uS η) φ p) +
          Λ / 2 * Real.exp (ω p)) (Icc uS (uS + η)) p.2) ∧
    (∀ p ∈ bnc09Quadrant uS η, p ≠ (uS, uS) →
      HasDerivWithinAt (fun t => partialU (bnc09Quadrant uS η) φ (p.1, t))
        (-(partialU (bnc09Quadrant uS η) r p * partialV (bnc09Quadrant uS η) φ p +
          partialV (bnc09Quadrant uS η) r p * partialU (bnc09Quadrant uS η) φ p) / (2 * r p))
        (Icc uS (uS + η)) p.2)

theorem mapsTo_cornerChart_quadrant (uS η : ℝ) :
    MapsTo (cornerChart uS) (quadrant η) (bnc09Quadrant uS η) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨by simp only [cornerChart]; linarith, by simp only [cornerChart]; linarith⟩,
    ⟨by simp only [cornerChart]; linarith, by simp only [cornerChart]; linarith⟩⟩

theorem uniqueDiffOn_bnc09Quadrant {uS η : ℝ} (hη : 0 < η) :
    UniqueDiffOn ℝ (bnc09Quadrant uS η) :=
  (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))

/-- Graph node BNC09-Rp-LOC#uniqueness, the quadrant step (CTMAIN-ORDER
Lemma U0, review C-3): an element of the quadrant class with `r(c) = 0`, `∂_v r(c) > 0` and
`∂_u r(c) < 0` is, in the AXC chart, an element of the landed `C1Class` carrier. -/
theorem quadrant_c1Class {Λ uS η : ℝ} {r ω φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hη : 0 < η)
    (hX : bnc09QuadrantClass Λ uS η r ω φ) (hr0 : r (uS, uS) = 0)
    (hA : 0 < partialV (bnc09Quadrant uS η) r (uS, uS))
    (hB : partialU (bnc09Quadrant uS η) r (uS, uS) < 0) :
    ∃ X : AxcGeo2.C1Class η Λ, X.r = r ∘ cornerChart uS ∧ X.ω = ω ∘ cornerChart uS ∧
      X.φ = φ ∘ cornerChart uS := by
  set Q := bnc09Quadrant uS η with hQdef
  obtain ⟨hr2, hω1, hφ1, hpos, hmr, hmω, hmφ⟩ := hX
  have hT := mapsTo_cornerChart_quadrant uS η
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_bnc09Quadrant hη
  have hIv : UniqueDiffOn ℝ (Icc uS (uS + η)) := uniqueDiffOn_Icc (by linarith)
  have hreg : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q →
      ContDiffOn ℝ 1 (f ∘ cornerChart uS) (quadrant η) :=
    fun hf => hf.comp ((contDiff_cornerChart uS).of_le (by norm_num)).contDiffOn hT
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ∀ q ∈ Q, DifferentiableWithinAt ℝ f Q q :=
    fun hf q hq => hf.differentiableOn one_ne_zero q hq
  have hpU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ∀ z ∈ quadrant η,
      partialU (quadrant η) (f ∘ cornerChart uS) z = -partialU Q f (cornerChart uS z) :=
    fun hf z hz => (partials_cornerChart hη hT hz (hd hf _ (hT hz))).1
  have hpV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ∀ z ∈ quadrant η,
      partialV (quadrant η) (f ∘ cornerChart uS) z = partialV Q f (cornerChart uS z) :=
    fun hf z hz => (partials_cornerChart hη hT hz (hd hf _ (hT hz))).2
  have hr1 : ContDiffOn ℝ 1 r Q := hr2.of_le (by norm_num)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ quadrant η := ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩
  have habs : |Λ| = -Λ := abs_of_neg hΛ
  -- the `v`-derivative of `∂_u f` within `Q` is the slice derivative
  have hvU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f Q → ∀ q ∈ Q,
      HasDerivWithinAt (fun t => partialU Q f (q.1, t))
        (partialV Q (partialU Q f) q) (Icc uS (uS + η)) q.2 := by
    intro f hf q hq
    have hg : ContDiffOn ℝ 1 (partialU Q f) Q := contDiffOn_partialU (n := 1) hf hQ
    exact hasDerivWithinAt_slice_v (hd hg q hq) (fun t ht => ⟨hq.1, ht⟩)
  -- shift of a `v`-slice derivative to the chart
  have hshift : ∀ {g : ℝ → ℝ} {val : ℝ} {y : ℝ}, y ∈ Icc 0 η →
      HasDerivWithinAt g val (Icc uS (uS + η)) (uS + y) →
      HasDerivWithinAt (fun t => -g (uS + t)) (-val) (Icc 0 η) y := by
    intro g val y hy hg
    have hh : HasDerivWithinAt (fun t : ℝ => uS + t) 1 (Icc 0 η) y :=
      ((hasDerivAt_id' y).const_add uS).hasDerivWithinAt
    have hc := hg.comp y hh (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hn := hc.neg
    rw [mul_one] at hn
    exact hn
  refine ⟨AxcGeo2.C1Class.mk (r ∘ cornerChart uS) (ω ∘ cornerChart uS)
    (φ ∘ cornerChart uS) hη hΛ (hreg hr1) (hreg hω1) (hreg hφ1) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    rfl, rfl, rfl⟩
  · simp only [Function.comp_apply, cornerChart_zero, hr0]
  · simp only [radiusA]
    rw [hpV hr1 _ h0, cornerChart_zero]
    exact hA
  · simp only [radiusB]
    rw [hpU hr1 _ h0, cornerChart_zero]
    linarith
  · intro z hz hz0
    apply hpos _ (hT hz)
    intro h
    apply hz0
    obtain ⟨x, y⟩ := z
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [cornerChart] at h1 h2
    rw [show x = 0 by linarith, show y = 0 by linarith]
  · intro z hz
    refine (hasDerivWithinAt_partialV_cornerChart hη hQ hT hr2 hz).congr_deriv ?_
    have hcl : cornerChart uS z ∈ closure (interior Q) :=
      GT03.mem_closure_interior_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
        (by
          refine ⟨(uS - η / 2, uS + η / 2), ?_⟩
          rw [interior_prod_eq, interior_Icc, interior_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩) (hT hz)
    rw [partialU_partialV_comm hr2 hQ (hT hz) hcl,
      (hIv _ (hT hz).2).eq_deriv _ (hvU hr2 _ (hT hz)) (hmr _ (hT hz))]
    simp only [AxcGeo2.radiusSource, Function.comp_apply, habs]
    ring
  · refine Or.inr (fun z hz => ?_)
    have hzq : z ∈ quadrant η := hz.1
    refine ((hshift hzq.2 (hmω _ (hT hzq))).congr_of_mem (fun t ht => ?_) hzq.2).congr_deriv ?_
    · exact hpU hω1 (z.1, t) ⟨hzq.1, ht⟩
    · simp only [AxcGeo2.omegaSource, AxcGeo2.scalarP, AxcGeo2.scalarQ, Function.comp_apply,
        habs]
      rw [hpU hφ1 z hzq, hpV hφ1 z hzq]
      ring
  · refine Or.inr (fun z hz => ?_)
    have hzq : z ∈ quadrant η := hz.1
    have hz0 : cornerChart uS z ≠ (uS, uS) := by
      intro h
      apply hz.2
      obtain ⟨x, y⟩ := z
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [cornerChart] at h1 h2
      rw [show x = 0 by linarith, show y = 0 by linarith]
      rfl
    refine ((hshift hzq.2 (hmφ _ (hT hzq) hz0)).congr_of_mem (fun t ht => ?_)
      hzq.2).congr_deriv ?_
    · exact hpU hφ1 (z.1, t) ⟨hzq.1, ht⟩
    · simp only [AxcGeo2.scalarSource, AxcGeo2.scalarP, AxcGeo2.scalarQ, radiusA, radiusB,
        Function.comp_apply]
      rw [hpU hφ1 z hzq, hpV hφ1 z hzq, hpU hr1 z hzq, hpV hr1 z hzq]
      ring

/-- Graph node BNC09-Rp-LOC#uniqueness, rectangles `A`, `B`: on a
nondegenerate closed rectangle inside `Q_η` not containing the vertex `c`, two elements of the
quadrant class with equal `(r, ω, φ)` on two characteristic edges coincide (landed GT-17, with
`r ≥ r₀ > 0` by compactness since `r > 0` off `c`). -/
theorem bnc09_rectangle_eq {Λ uS η u₀ u₁ v₀ v₁ : ℝ} {r ω φ r' ω' φ' : ℝ × ℝ → ℝ} (hη : 0 < η)
    (hX : bnc09QuadrantClass Λ uS η r ω φ) (hX' : bnc09QuadrantClass Λ uS η r' ω' φ')
    (hR : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ bnc09Quadrant uS η)
    (hc : ((uS, uS) : ℝ × ℝ) ∉ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
    (hL : ∀ v ∈ uIcc v₀ v₁, r (u₀, v) = r' (u₀, v) ∧ ω (u₀, v) = ω' (u₀, v) ∧
      φ (u₀, v) = φ' (u₀, v))
    (hB : ∀ u ∈ uIcc u₀ u₁, r (u, v₀) = r' (u, v₀) ∧ ω (u, v₀) = ω' (u, v₀) ∧
      φ (u, v₀) = φ' (u, v₀)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r p = r' p ∧ ω p = ω' p ∧ φ p = φ' p := by
  set Q := bnc09Quadrant uS η with hQdef
  set R := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hRdef
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_bnc09Quadrant hη
  have hsubv : uIcc v₀ v₁ ⊆ Icc uS (uS + η) := fun t ht =>
    (hR (show ((u₀, t) : ℝ × ℝ) ∈ R from ⟨left_mem_uIcc, ht⟩)).2
  have hW : ∀ {r ω φ : ℝ × ℝ → ℝ}, bnc09QuadrantClass Λ uS η r ω φ →
      Goursat.IsC1WaveSolution Λ u₀ u₁ v₀ v₁ (fun p => (r p, ω p, φ p))
        (fun p => (partialU Q r p, partialU Q ω p, partialU Q φ p))
        (fun p => (partialV Q r p, partialV Q ω p, partialV Q φ p)) := by
    intro r ω φ h
    obtain ⟨hr2, hω1, hφ1, -, hmr, hmω, hmφ⟩ := h
    have hr1 : ContDiffOn ℝ 1 r Q := hr2.of_le (by norm_num)
    have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ∀ q ∈ Q,
        DifferentiableWithinAt ℝ f Q q := fun hf q hq => hf.differentiableOn one_ne_zero q hq
    have hcU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ContinuousOn (partialU Q f) Q :=
      fun hf => (contDiffOn_partialU (n := 0) (hf.of_le (by norm_num)) hQ).continuousOn
    have hcV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f Q → ContinuousOn (partialV Q f) Q :=
      fun hf => (contDiffOn_partialV (n := 0) (hf.of_le (by norm_num)) hQ).continuousOn
    refine ⟨(hr1.continuousOn.prodMk (hω1.continuousOn.prodMk hφ1.continuousOn)).mono hR,
      ((hcU hr1).prodMk ((hcU hω1).prodMk (hcU hφ1))).mono hR,
      ((hcV hr1).prodMk ((hcV hω1).prodMk (hcV hφ1))).mono hR, ?_, ?_, ?_⟩
    · intro p hp
      have hm : MapsTo (fun s => ((s, p.2) : ℝ × ℝ)) (uIcc u₀ u₁) Q :=
        fun s hs => hR ⟨hs, hp.2⟩
      exact (hasDerivWithinAt_slice_u (hd hr1 p (hR hp)) hm).prodMk
        ((hasDerivWithinAt_slice_u (hd hω1 p (hR hp)) hm).prodMk
          (hasDerivWithinAt_slice_u (hd hφ1 p (hR hp)) hm))
    · intro p hp
      have hm : MapsTo (fun t => ((p.1, t) : ℝ × ℝ)) (uIcc v₀ v₁) Q :=
        fun t ht => hR ⟨hp.1, ht⟩
      exact (hasDerivWithinAt_slice_v (hd hr1 p (hR hp)) hm).prodMk
        ((hasDerivWithinAt_slice_v (hd hω1 p (hR hp)) hm).prodMk
          (hasDerivWithinAt_slice_v (hd hφ1 p (hR hp)) hm))
    · intro p hp
      have hpc : p ≠ (uS, uS) := fun h => hc (h ▸ hp)
      exact ((hmr p (hR hp)).mono hsubv).prodMk (((hmω p (hR hp)).mono hsubv).prodMk
        ((hmφ p (hR hp) hpc).mono hsubv))
  have hRc : IsCompact R := isCompact_uIcc.prod isCompact_uIcc
  have hRne : R.Nonempty := ⟨(u₀, v₀), left_mem_uIcc, left_mem_uIcc⟩
  have hposR : ∀ {r ω φ : ℝ × ℝ → ℝ}, bnc09QuadrantClass Λ uS η r ω φ →
      ∃ c > 0, ∀ p ∈ R, c ≤ r p := by
    intro r ω φ h
    obtain ⟨p₀, hp₀, hmin⟩ := hRc.exists_isMinOn hRne (h.1.continuousOn.mono hR)
    exact ⟨r p₀, h.2.2.2.1 p₀ (hR hp₀) (fun e => hc (e ▸ hp₀)), fun p hp => hmin hp⟩
  obtain ⟨c₁, hc₁, hm₁⟩ := hposR hX
  obtain ⟨c₂, hc₂, hm₂⟩ := hposR hX'
  have h := Goursat.gt17_uniqueness (lt_min hc₁ hc₂) (hW hX) (hW hX')
    (fun p hp => (min_le_left _ _).trans (hm₁ p hp))
    (fun p hp => (min_le_right _ _).trans (hm₂ p hp))
    (fun v hv => by
      obtain ⟨e1, e2, e3⟩ := hL v hv
      simp only [e1, e2, e3])
    (fun u hu' => by
      obtain ⟨e1, e2, e3⟩ := hB u hu'
      simp only [e1, e2, e3])
  intro p hp
  have hp' := h p hp
  simp only [Prod.mk.injEq] at hp'
  exact hp'

/-- Graph node BNC09-Rp-LOC#uniqueness ( and L.302–307), for two solutions on
`K_η = Δ(u_ε-η, u_ε) ∪ Q_η` (`bnc04Domain (u_ε-η) u_ε (u_ε+η)`) in the stated uniqueness class:
`C²` double-null solutions (`Ω² = e^ω`) on the left triangle with `r > 0` off `Γ` and the
centre-normalized centre datum `a` (`r = 0`, `∂_v r = 1/2`, `ω = 0`, `φ = a` on `Γ`), and on the
quadrant `φ, ω ∈ C¹`, `r ∈ C²`, `r > 0` off `c` (`bnc09QuadrantClass`), with the same cone data on
`E₂ = {u_ε} × [u_ε, u_ε+η]` (whose radius has slope `1/2` at `c`, the order-one part of the
BN-06 jet agreement). With `X = (r, ω, φ)` in the role of `X_ε` (`= S_ε` on the left triangle,
`= X_∞` on the quadrant): there is `η' > 0` (depending on `X'`) such that `X' = X` on the left
triangle, on `Q_{η'}`, on `A = [0,η'] × [η'/2,η]` and on `B = [η'/2,η] × [0,η]` (AXC chart
`x = u_ε - u`, `y = v - u_ε`), `Q_{η'} ∪ A ∪ B = Q_η`, and hence `X' = X` on `K_η`. -/
theorem bnc09Rp_uniqueness {Λ uS η : ℝ} (hΛ : Λ < 0) (hη : 0 < η) {a : ℝ → ℝ}
    {r ω φ r' ω' φ' : ℝ × ℝ → ℝ}
    (hΔ : IsDoubleNullSolution 2 Λ (centreTriangle (uS - η) uS) (fun p => Real.exp (ω p)) r φ)
    (hΔ' : IsDoubleNullSolution 2 Λ (centreTriangle (uS - η) uS)
      (fun p => Real.exp (ω' p)) r' φ')
    (hposΔ : ∀ p ∈ centreTriangle (uS - η) uS, p.1 < p.2 → 0 < r p)
    (hposΔ' : ∀ p ∈ centreTriangle (uS - η) uS, p.1 < p.2 → 0 < r' p)
    (hcen : ∀ t ∈ Icc (uS - η) uS, r (t, t) = 0 ∧
      partialV (centreTriangle (uS - η) uS) r (t, t) = 1 / 2 ∧ ω (t, t) = 0 ∧ φ (t, t) = a t)
    (hcen' : ∀ t ∈ Icc (uS - η) uS, r' (t, t) = 0 ∧
      partialV (centreTriangle (uS - η) uS) r' (t, t) = 1 / 2 ∧ ω' (t, t) = 0 ∧ φ' (t, t) = a t)
    (hQ : bnc09QuadrantClass Λ uS η r ω φ) (hQ' : bnc09QuadrantClass Λ uS η r' ω' φ')
    (hcone : HasDerivWithinAt (fun v => r (uS, v)) (1 / 2) (Icc uS (uS + η)) uS)
    (hE : ∀ v ∈ Icc uS (uS + η),
      r (uS, v) = r' (uS, v) ∧ ω (uS, v) = ω' (uS, v) ∧ φ (uS, v) = φ' (uS, v)) :
    ∃ η' > 0, η' ≤ η ∧
      (∀ p ∈ centreTriangle (uS - η) uS, r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p) ∧
      (∀ p ∈ bnc09Quadrant uS η', r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p) ∧
      (∀ p ∈ Icc (uS - η') uS ×ˢ Icc (uS + η' / 2) (uS + η),
        r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p) ∧
      (∀ p ∈ Icc (uS - η) (uS - η' / 2) ×ˢ Icc uS (uS + η),
        r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p) ∧
      bnc09Quadrant uS η' ∪ Icc (uS - η') uS ×ˢ Icc (uS + η' / 2) (uS + η) ∪
        Icc (uS - η) (uS - η' / 2) ×ˢ Icc uS (uS + η) = bnc09Quadrant uS η ∧
      (∀ p ∈ bnc04Domain (uS - η) uS (uS + η), r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p) := by
  set Δ := centreTriangle (uS - η) uS with hΔdef
  set Q := bnc09Quadrant uS η with hQdef
  have hab : uS - η < uS := by linarith
  have huS : uS ∈ Icc (uS - η) uS := ⟨hab.le, le_rfl⟩
  have hcΔ : ((uS, uS) : ℝ × ℝ) ∈ Δ := ⟨hab.le, le_rfl, le_rfl⟩
  have hcQ : ((uS, uS) : ℝ × ℝ) ∈ Q := ⟨huS, ⟨le_rfl, by linarith⟩⟩
  have hIu : UniqueDiffOn ℝ (Icc (uS - η) uS) := uniqueDiffOn_Icc hab
  have hIv : UniqueDiffOn ℝ (Icc uS (uS + η)) := uniqueDiffOn_Icc (by linarith)
  -- step 1: the left triangle (GT-CT-14 step 8)
  obtain ⟨eΩ, er, eφ⟩ := bnc04_centreTriangle_eq hΛ hab hΔ' hΔ hposΔ' hposΔ
    (fun t ht => (hcen' t ht).1) (fun t ht => (hcen t ht).1)
    (fun t ht => (hcen' t ht).2.1) (fun t ht => (hcen t ht).2.1)
    (fun t ht => by simp only [(hcen' t ht).2.2.1, Real.exp_zero])
    (fun t ht => by simp only [(hcen t ht).2.2.1, Real.exp_zero])
    (fun t ht => ((hcen' t ht).2.2.2).trans ((hcen t ht).2.2.2).symm)
  have hT1 : ∀ p ∈ Δ, r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p :=
    fun p hp => ⟨er hp, Real.exp_injective (eΩ hp), eφ hp⟩
  -- vertex slopes within `Q`
  have hUQ : ∀ {r ω φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 2 Λ Δ (fun p => Real.exp (ω p)) r φ →
      (∀ t ∈ Icc (uS - η) uS, r (t, t) = 0 ∧ partialV Δ r (t, t) = 1 / 2 ∧ ω (t, t) = 0 ∧
        φ (t, t) = a t) →
      bnc09QuadrantClass Λ uS η r ω φ → partialU Q r (uS, uS) = -(1 / 2) := by
    intro r ω φ hs hc hq
    have hrΔ : DifferentiableWithinAt ℝ r Δ (uS, uS) :=
      ((hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Δ)).differentiableOn one_ne_zero _ hcΔ
    have hrQ : DifferentiableWithinAt ℝ r Q (uS, uS) :=
      (hq.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Q).differentiableOn one_ne_zero _ hcQ
    have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ Δ} uS := by
      rw [hΔdef, centreTriangle_diag]
      exact hIu uS huS
    have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hrΔ
      (fun s hs' => (hc s ⟨hs'.1, hs'.2.2⟩).1) hdiag (hs.2.1 _ hcΔ) hcΔ
    rw [(hc uS huS).2.1] at htan
    have h1 := hasDerivWithinAt_slice_u (I := Icc (uS - η) uS) hrΔ
      (fun s hs => show ((s, uS) : ℝ × ℝ) ∈ Δ from ⟨hs.1, hs.2, le_rfl⟩)
    have h2 := hasDerivWithinAt_slice_u (I := Icc (uS - η) uS) hrQ
      (fun s hs => show ((s, uS) : ℝ × ℝ) ∈ Q from ⟨hs, ⟨le_rfl, by linarith⟩⟩)
    have := (hIu uS huS).eq_deriv _ h1 h2
    linarith
  have hVQ : partialV Q r (uS, uS) = 1 / 2 := by
    have hrQ : DifferentiableWithinAt ℝ r Q (uS, uS) :=
      (hQ.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Q).differentiableOn one_ne_zero _ hcQ
    have h2 := hasDerivWithinAt_slice_v (I := Icc uS (uS + η)) hrQ
      (fun t ht => show ((uS, t) : ℝ × ℝ) ∈ Q from ⟨huS, ht⟩)
    exact (hIv uS ⟨le_rfl, by linarith⟩).eq_deriv _ h2 hcone
  have hVQ' : partialV Q r' (uS, uS) = 1 / 2 := by
    have hrQ : DifferentiableWithinAt ℝ r' Q (uS, uS) :=
      (hQ'.1.of_le (by norm_num) : ContDiffOn ℝ 1 r' Q).differentiableOn one_ne_zero _ hcQ
    have h2 := hasDerivWithinAt_slice_v (I := Icc uS (uS + η)) hrQ
      (fun t ht => show ((uS, t) : ℝ × ℝ) ∈ Q from ⟨huS, ht⟩)
    exact (hIv uS ⟨le_rfl, by linarith⟩).eq_deriv _ h2
      (hcone.congr_of_mem (fun t ht => ((hE t ht).1).symm) ⟨le_rfl, by linarith⟩)
  have hU := hUQ hΔ hcen hQ
  have hU' := hUQ hΔ' hcen' hQ'
  -- step 3: the corner quadrant (AXC-U)
  obtain ⟨X, hXr, hXω, hXφ⟩ := quadrant_c1Class hΛ hη hQ (hcen uS huS).1
    (by rw [hVQ]; norm_num) (by rw [hU]; norm_num)
  obtain ⟨X', hXr', hXω', hXφ'⟩ := quadrant_c1Class hΛ hη hQ' (hcen' uS huS).1
    (by rw [hVQ']; norm_num) (by rw [hU']; norm_num)
  obtain ⟨η', hη', hη'le, hcor⟩ := cornerAgreement_of_c1Class hη
    (mapsTo_cornerChart_quadrant uS η) hQ.1 hQ.2.1 hQ.2.2.1 hQ'.2.2.1 X X' hXr hXω hXφ
    hXr' hXω' hXφ' (hcen uS huS).1 hVQ hU
    (fun x hx => by
      have hm : cornerChart uS (x, 0) ∈ Δ := by
        simp only [cornerChart, add_zero]
        exact ⟨by linarith [hx.2], by linarith [hx.1], le_rfl⟩
      obtain ⟨a1, a2, a3⟩ := hT1 _ hm
      exact ⟨a2.symm, a1.symm, a3.symm⟩)
    (fun y hy => by
      simp only [cornerChart, sub_zero]
      obtain ⟨a1, a2, a3⟩ := hE (uS + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨a2, a1, a3⟩)
  have hQη' : ∀ p ∈ bnc09Quadrant uS η', r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p := by
    intro p hp
    have hz : ((uS - p.1, p.2 - uS) : ℝ × ℝ) ∈ quadrant η' :=
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hTp : cornerChart uS (uS - p.1, p.2 - uS) = p := by
      simp only [cornerChart]
      ext <;> simp
    obtain ⟨a1, a2, a3⟩ := hcor _ hz
    rw [hTp] at a1 a2 a3
    exact ⟨a2.symm, a1.symm, a3.symm⟩
  -- step 4: rectangle A
  have hAeq : uIcc uS (uS - η') ×ˢ uIcc (uS + η' / 2) (uS + η) =
      Icc (uS - η') uS ×ˢ Icc (uS + η' / 2) (uS + η) := by
    rw [uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
  have hA : ∀ p ∈ Icc (uS - η') uS ×ˢ Icc (uS + η' / 2) (uS + η),
      r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p := by
    rw [← hAeq]
    refine bnc09_rectangle_eq hη hQ' hQ ?_ ?_ ?_ ?_
    · rw [hAeq]
      exact fun p hp => ⟨⟨by linarith [hp.1.1, hη'le], hp.1.2⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
    · rw [hAeq]
      exact fun h => by linarith [h.2.1]
    · intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      obtain ⟨a1, a2, a3⟩ := hE v ⟨by linarith [hv.1], hv.2⟩
      exact ⟨a1.symm, a2.symm, a3.symm⟩
    · intro u hu
      rw [uIcc_of_ge (by linarith)] at hu
      exact hQη' _ ⟨hu, ⟨by linarith, by linarith⟩⟩
  -- step 4: rectangle B
  have hBeq : uIcc (uS - η' / 2) (uS - η) ×ˢ uIcc uS (uS + η) =
      Icc (uS - η) (uS - η' / 2) ×ˢ Icc uS (uS + η) := by
    rw [uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
  have hB : ∀ p ∈ Icc (uS - η) (uS - η' / 2) ×ˢ Icc uS (uS + η),
      r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p := by
    rw [← hBeq]
    refine bnc09_rectangle_eq hη hQ' hQ ?_ ?_ ?_ ?_
    · rw [hBeq]
      exact fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
    · rw [hBeq]
      exact fun h => by linarith [h.1.2]
    · intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      by_cases hvη : v ≤ uS + η'
      · exact hQη' _ ⟨⟨by linarith, by linarith⟩, ⟨hv.1, hvη⟩⟩
      · exact hA _ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hv.2⟩⟩
    · intro u hu
      rw [uIcc_of_ge (by linarith)] at hu
      exact hT1 _ ⟨hu.1, by linarith [hu.2], le_rfl⟩
  -- the cover of `Q_η`
  have hcover : bnc09Quadrant uS η' ∪ Icc (uS - η') uS ×ˢ Icc (uS + η' / 2) (uS + η) ∪
      Icc (uS - η) (uS - η' / 2) ×ˢ Icc uS (uS + η) = bnc09Quadrant uS η := by
    ext ⟨u, v⟩
    simp only [bnc09Quadrant, mem_union, mem_prod, mem_Icc]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨⟨by linarith, h.1.2⟩, ⟨h.2.1, by linarith⟩⟩
      · exact ⟨⟨by linarith, h.1.2⟩, ⟨by linarith, h.2.2⟩⟩
      · exact ⟨⟨h.1.1, by linarith⟩, h.2⟩
    · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      by_cases hx : uS - η' ≤ u
      · by_cases hy : v ≤ uS + η'
        · exact Or.inl (Or.inl ⟨⟨hx, hu2⟩, ⟨hv1, hy⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, hu2⟩, ⟨by linarith, hv2⟩⟩)
      · exact Or.inr ⟨⟨hu1, by linarith⟩, ⟨hv1, hv2⟩⟩
  have hQall : ∀ p ∈ Q, r' p = r p ∧ ω' p = ω p ∧ φ' p = φ p := by
    intro p hp
    rw [hQdef, ← hcover] at hp
    rcases hp with (h | h) | h
    · exact hQη' p h
    · exact hA p h
    · exact hB p h
  refine ⟨η', hη', hη'le, hT1, hQη', hA, hB, hcover, ?_⟩
  rintro ⟨u, v⟩ ⟨hu1, hu2, huv, hv2⟩
  by_cases hv : v ≤ uS
  · exact hT1 _ ⟨hu1, huv, hv⟩
  · exact hQall _ ⟨⟨hu1, hu2⟩, ⟨by linarith, hv2⟩⟩

end CriticalCollapse.Bnc181
