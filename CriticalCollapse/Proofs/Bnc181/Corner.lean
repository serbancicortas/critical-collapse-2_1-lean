module

public import CriticalCollapse.Proofs.Bnc181.Assembly
public import CriticalCollapse.Proofs.AxcC1F.Theorem

/-!
Step 3 of BNC-04 concerns the corner quadrant
`Q_η = [u_*-η, u_*] × [u_*, u_*+η]`, written in the AXC coordinates `x = u_* - u`, `y = v - u_*`
(CTMAIN-ORDER §B.1: `P = -∂_x φ = ∂_u φ`, `Q = ∂_y φ = ∂_v φ`, `A = ∂_y r = ∂_v r`,
`B = ∂_x r = -∂_u r`). A `C²` double-null solution is transferred to the `C1Class`
carrier, and C¹-class uniqueness (`AxcC1F.gtAxcC1Solution_uniqueness`) is applied.
-/

@[expose] public section

namespace CriticalCollapse.Bnc181

open Set CentreExt DoubleNull AxcC1F AxcEU AxcK3Verified AxcLip

/-- The AXC chart `(x, y) ↦ (u, v) = (u_* - x, u_* + y)` of the corner quadrant
(: `x := u_ε - u`, `y := v - u_ε`). -/
def cornerChart (uS : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (uS - z.1, uS + z.2)

theorem hasFDerivAt_cornerChart (uS : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (cornerChart uS)
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => uS - w.1) (-(ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    exact (hasFDerivAt_fst (p := z)).const_sub uS
  have h2 : HasFDerivAt (fun w : ℝ × ℝ => uS + w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    exact (hasFDerivAt_snd (p := z)).const_add uS
  exact h1.prodMk h2

theorem uniqueDiffOn_quadrant {η : ℝ} (hη : 0 < η) : UniqueDiffOn ℝ (quadrant η) :=
  (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)

/-- Within-quadrant partials of a field pulled back by the corner chart: `∂_x = -∂_u`,
`∂_y = ∂_v`, all derivatives within the respective closed domains. -/
theorem partials_cornerChart {K : Set (ℝ × ℝ)} {η uS : ℝ} (hη : 0 < η)
    (hT : MapsTo (cornerChart uS) (quadrant η) K) {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ quadrant η) (hf : DifferentiableWithinAt ℝ f K (cornerChart uS z)) :
    partialU (quadrant η) (f ∘ cornerChart uS) z = -partialU K f (cornerChart uS z) ∧
      partialV (quadrant η) (f ∘ cornerChart uS) z = partialV K f (cornerChart uS z) := by
  have hc := hf.hasFDerivWithinAt.comp z (hasFDerivAt_cornerChart uS z).hasFDerivWithinAt hT
  have he := hc.fderivWithin (uniqueDiffOn_quadrant hη z hz)
  constructor
  · simp only [partialU, he]
    have : ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    rw [ContinuousLinearMap.comp_apply, this, map_neg]
  · simp only [partialV, he]
    have : ((-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by simp
    rw [ContinuousLinearMap.comp_apply, this]

/-- The `x`-derivative of the pulled-back `∂_y`: if `f` is `C²` within `K`, then
`t ↦ ∂_y (f ∘ T)(t, y)` has derivative `-∂_u ∂_v f` within `[0, η]`. -/
theorem hasDerivWithinAt_partialV_cornerChart {K : Set (ℝ × ℝ)} {η uS : ℝ} (hη : 0 < η)
    (hK : UniqueDiffOn ℝ K) (hT : MapsTo (cornerChart uS) (quadrant η) K)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f K) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    HasDerivWithinAt (fun t => partialV (quadrant η) (f ∘ cornerChart uS) (t, z.2))
      (-partialU K (partialV K f) (cornerChart uS z)) (Icc 0 η) z.1 := by
  have hg : ContDiffOn ℝ 1 (partialV K f) K := contDiffOn_partialV (n := 1) hf hK
  have hTz : cornerChart uS z ∈ K := hT hz
  have hgd : DifferentiableWithinAt ℝ (partialV K f) K (cornerChart uS z) :=
    hg.differentiableOn (by norm_num) _ hTz
  let γ : ℝ → ℝ × ℝ := fun t => (uS - t, uS + z.2)
  have hγ : HasDerivAt γ ((-1 : ℝ), (0 : ℝ)) z.1 := by
    have h1 : HasDerivAt (fun t : ℝ => uS - t) (-1) z.1 := by
      exact (hasDerivAt_id' z.1).const_sub uS
    exact h1.prodMk (hasDerivAt_const z.1 (uS + z.2))
  have hγmap : MapsTo γ (Icc 0 η) K := fun t ht => @hT (t, z.2) ⟨ht, hz.2⟩
  have hγz : γ z.1 = cornerChart uS z := rfl
  have hcomp := (hγz ▸ hgd).hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hγ.hasDerivWithinAt
    hγmap
  have hval : fderivWithin ℝ (partialV K f) K (cornerChart uS z) ((-1 : ℝ), (0 : ℝ)) =
      -partialU K (partialV K f) (cornerChart uS z) := by
    rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg]
    rfl
  rw [hγz, hval] at hcomp
  refine hcomp.congr_of_mem (fun t ht => ?_) hz.1
  have htq : (t, z.2) ∈ quadrant η := ⟨ht, hz.2⟩
  have hfd : DifferentiableWithinAt ℝ f K (cornerChart uS (t, z.2)) :=
    hf.differentiableOn (by norm_num) _ (hT htq)
  exact (partials_cornerChart hη hT htq hfd).2

theorem cornerChart_zero (uS : ℝ) : cornerChart uS (0, 0) = (uS, uS) := by
  simp [cornerChart]

theorem contDiff_cornerChart (uS : ℝ) : ContDiff ℝ 2 (cornerChart uS) := by
  unfold cornerChart
  fun_prop

/-- Graph node BNC-04, step 3 (CTMAIN-ORDER §B.1 and review C-6:
"C² solutions are in the C¹ class"): a `C²` double-null solution whose radius vanishes at the
vertex with `∂_v r > 0 > ∂_u r` there and is positive elsewhere on the corner quadrant is, in the
AXC chart, an element of the landed `C1Class` carrier, with `ω = log Ω²`. -/
theorem corner_c1Class {Λ uS η : ℝ} {K : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hs : IsDoubleNullSolution 2 Λ K Ω r φ)
    (hT : MapsTo (cornerChart uS) (quadrant η) K) (hr0 : r (uS, uS) = 0)
    (hA : 0 < partialV K r (uS, uS)) (hB : partialU K r (uS, uS) < 0)
    (hpos : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r (cornerChart uS z)) :
    ∃ X : AxcGeo2.C1Class η Λ, X.r = r ∘ cornerChart uS ∧
      X.ω = (fun q => Real.log (Ω q)) ∘ cornerChart uS ∧ X.φ = φ ∘ cornerChart uS := by
  obtain ⟨-, hK, hΩc, hrc, hφc, hΩpos, heq⟩ := hs
  have hr2 : ContDiffOn ℝ 2 r K := hrc.of_le (by norm_num)
  have hω2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) K :=
    hΩc.log (fun q hq => (hΩpos q hq).ne')
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ z ∈ quadrant η,
      DifferentiableWithinAt ℝ f K (cornerChart uS z) :=
    fun hf z hz => hf.differentiableOn (by norm_num) _ (hT hz)
  have hreg : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K →
      ContDiffOn ℝ 1 (f ∘ cornerChart uS) (quadrant η) :=
    fun hf => (hf.of_le (by norm_num)).comp
      ((contDiff_cornerChart uS).of_le (by norm_num)).contDiffOn hT
  have hpU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ z ∈ quadrant η,
      partialU (quadrant η) (f ∘ cornerChart uS) z = -partialU K f (cornerChart uS z) :=
    fun hf z hz => (partials_cornerChart hη hT hz (hd hf z hz)).1
  have hpV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ z ∈ quadrant η,
      partialV (quadrant η) (f ∘ cornerChart uS) z = partialV K f (cornerChart uS z) :=
    fun hf z hz => (partials_cornerChart hη hT hz (hd hf z hz)).2
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ quadrant η := ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩
  have habs : |Λ| = -Λ := abs_of_neg hΛ
  refine ⟨AxcGeo2.C1Class.mk (r ∘ cornerChart uS) ((fun q => Real.log (Ω q)) ∘ cornerChart uS)
    (φ ∘ cornerChart uS) hη hΛ (hreg hr2) (hreg hω2) (hreg hφc) ?_ ?_ ?_ hpos ?_ ?_ ?_,
    rfl, rfl, rfl⟩
  · simp only [Function.comp_apply, cornerChart_zero, hr0]
  · simp only [radiusA]
    rw [hpV hr2 _ h0, cornerChart_zero]
    exact hA
  · simp only [radiusB]
    rw [hpU hr2 _ h0, cornerChart_zero]
    linarith
  · intro z hz
    refine (hasDerivWithinAt_partialV_cornerChart hη hK hT hr2 hz).congr_deriv ?_
    have e := (heq _ (hT hz)).2.1
    simp only [AxcGeo2.radiusSource, Function.comp_apply,
      Real.exp_log (hΩpos _ (hT hz)), habs]
    linarith
  · refine Or.inl (fun z hz => ?_)
    have hzq : z ∈ quadrant η := hz.1
    refine (hasDerivWithinAt_partialV_cornerChart hη hK hT hω2 hzq).congr_deriv ?_
    have e := (heq _ (hT hzq)).2.2.1
    simp only [AxcGeo2.omegaSource, AxcGeo2.scalarP, AxcGeo2.scalarQ, Function.comp_apply,
      Real.exp_log (hΩpos _ (hT hzq)), habs]
    rw [hpU hφc z hzq, hpV hφc z hzq]
    linarith
  · refine Or.inl (fun z hz => ?_)
    have hzq : z ∈ quadrant η := hz.1
    have hz0 : z ≠ (0, 0) := hz.2
    refine (hasDerivWithinAt_partialV_cornerChart hη hK hT hφc hzq).congr_deriv ?_
    have e := (heq _ (hT hzq)).1
    have hrz := hpos z hzq hz0
    simp only [AxcGeo2.scalarSource, AxcGeo2.scalarP, AxcGeo2.scalarQ, radiusA, radiusB,
      Function.comp_apply]
    rw [hpU hφc z hzq, hpV hφc z hzq, hpU hr2 z hzq, hpV hr2 z hzq]
    field_simp
    linarith

/-- Along the edge `y = 0` of the quadrant, the within-quadrant `∂_x` is the derivative of the
edge trace. -/
theorem hasDerivWithinAt_edge_x {η : ℝ} (hη : 0 ≤ η) {F : ℝ × ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableWithinAt ℝ F (quadrant η) (x, 0)) :
    HasDerivWithinAt (fun t => F (t, 0)) (partialU (quadrant η) F (x, 0)) (Icc 0 η) x := by
  have hγ : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ))
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt x hγ.hasDerivWithinAt
    (fun t ht => show ((t, (0 : ℝ)) : ℝ × ℝ) ∈ quadrant η from ⟨ht, ⟨le_rfl, hη⟩⟩)

/-- Along the edge `x = 0` of the quadrant, the within-quadrant `∂_y` is the derivative of the
edge trace. -/
theorem hasDerivWithinAt_edge_y {η : ℝ} (hη : 0 ≤ η) {F : ℝ × ℝ → ℝ} {y : ℝ}
    (hF : DifferentiableWithinAt ℝ F (quadrant η) (0, y)) :
    HasDerivWithinAt (fun t => F (0, t)) (partialV (quadrant η) F (0, y)) (Icc 0 η) y := by
  have hγ : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id' y)
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt y hγ.hasDerivWithinAt
    (fun t ht => show (((0 : ℝ), t) : ℝ × ℝ) ∈ quadrant η from ⟨⟨le_rfl, hη⟩, ht⟩)

/-- Graph node BNC-04, step 3: two `C²` double-null solutions on a
domain containing the corner quadrant, with `r = 0`, `∂_v r = 1/2`, `∂_u r = -1/2` at the vertex,
`r > 0` elsewhere on the quadrant, and the same `(Ω², r, φ)` on its two edges `E₁` (`y = 0`) and
`E₂` (`x = 0`), coincide on a smaller corner quadrant. The H-E edge data with
`a = b = a_* = 1/2` are built from the traces (bounds by compactness), and the landed C¹-class
uniqueness `AxcC1F.gtAxcC1Solution_uniqueness` (GT-AXC#c1-solution, step 5) is applied. -/
theorem bnc04_cornerAgreement {Λ uS η : ℝ} {K : Set (ℝ × ℝ)}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hη : 0 < η)
    (h₁ : IsDoubleNullSolution 2 Λ K Ω₁ r₁ φ₁) (h₂ : IsDoubleNullSolution 2 Λ K Ω₂ r₂ φ₂)
    (hT : MapsTo (cornerChart uS) (quadrant η) K)
    (hr0₁ : r₁ (uS, uS) = 0) (hr0₂ : r₂ (uS, uS) = 0)
    (hA₁ : partialV K r₁ (uS, uS) = 1 / 2) (hA₂ : partialV K r₂ (uS, uS) = 1 / 2)
    (hB₁ : partialU K r₁ (uS, uS) = -(1 / 2)) (hB₂ : partialU K r₂ (uS, uS) = -(1 / 2))
    (hpos₁ : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r₁ (cornerChart uS z))
    (hpos₂ : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r₂ (cornerChart uS z))
    (hE₁ : ∀ x ∈ Icc 0 η, Ω₁ (cornerChart uS (x, 0)) = Ω₂ (cornerChart uS (x, 0)) ∧
      r₁ (cornerChart uS (x, 0)) = r₂ (cornerChart uS (x, 0)) ∧
      φ₁ (cornerChart uS (x, 0)) = φ₂ (cornerChart uS (x, 0)))
    (hE₂ : ∀ y ∈ Icc 0 η, Ω₁ (cornerChart uS (0, y)) = Ω₂ (cornerChart uS (0, y)) ∧
      r₁ (cornerChart uS (0, y)) = r₂ (cornerChart uS (0, y)) ∧
      φ₁ (cornerChart uS (0, y)) = φ₂ (cornerChart uS (0, y))) :
    ∃ η' > 0, η' ≤ η ∧ ∀ z ∈ quadrant η',
      Ω₁ (cornerChart uS z) = Ω₂ (cornerChart uS z) ∧
      r₁ (cornerChart uS z) = r₂ (cornerChart uS z) ∧
      φ₁ (cornerChart uS z) = φ₂ (cornerChart uS z) := by
  obtain ⟨X₁, hXr₁, hXω₁, hXφ₁⟩ := corner_c1Class hΛ hη h₁ hT hr0₁ (by rw [hA₁]; norm_num)
    (by rw [hB₁]; norm_num) hpos₁
  obtain ⟨X₂, hXr₂, hXω₂, hXφ₂⟩ := corner_c1Class hΛ hη h₂ hT hr0₂ (by rw [hA₂]; norm_num)
    (by rw [hB₂]; norm_num) hpos₂
  set T := cornerChart uS with hTdef
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) η) := uniqueDiffOn_Icc hη
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη.le⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ quadrant η := ⟨h0I, h0I⟩
  obtain ⟨-, hK, hΩc₁, hrc₁, hφc₁, hΩpos₁, -⟩ := h₁
  obtain ⟨-, -, hΩc₂, hrc₂, hφc₂, hΩpos₂, -⟩ := h₂
  have hω₁ : ContDiffOn ℝ 2 (fun q => Real.log (Ω₁ q)) K :=
    hΩc₁.log (fun q hq => (hΩpos₁ q hq).ne')
  have hr₁2 : ContDiffOn ℝ 2 r₁ K := hrc₁.of_le (by norm_num)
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
  have hQd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ z ∈ quadrant η,
      DifferentiableWithinAt ℝ (f ∘ T) (quadrant η) z := fun hf z hz =>
    ((hf.comp ((contDiff_cornerChart uS).contDiffOn) hT).differentiableOn
      (by norm_num)) z hz
  -- the tangential derivatives along the edges
  have hdx : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ x ∈ Icc 0 η,
      derivWithin (fun t => f (T (t, 0))) (Icc 0 η) x = partialU (quadrant η) (f ∘ T) (x, 0) :=
    fun hf x hx => (hasDerivWithinAt_edge_x hη.le (hQd hf (x, 0) ⟨hx, h0I⟩)).derivWithin (hI x hx)
  have hdy : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f K → ∀ y ∈ Icc 0 η,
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
  have hd1 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 2 g (Icc 0 η) →
      ContinuousOn (derivWithin g (Icc 0 η)) (Icc 0 η) := fun hg =>
    (hg.derivWithin hI (m := 1) (by norm_num)).continuousOn
  let e : Edges := ⟨fun x => r₁ (T (x, 0)), fun y => r₁ (T (0, y)),
    fun x => Real.log (Ω₁ (T (x, 0))), fun y => Real.log (Ω₁ (T (0, y))),
    fun x => AxcGeo2.scalarP η (φ₁ ∘ T) (x, 0), fun y => AxcGeo2.scalarQ η (φ₁ ∘ T) (0, y)⟩
  obtain ⟨C₁, hC₁⟩ := hbd (hd2 (hedx (n := 2) (by norm_num) hr₁2))
  obtain ⟨C₂, hC₂⟩ := hbd (hd2 (hedy (n := 2) (by norm_num) hr₁2))
  obtain ⟨C₃, hC₃⟩ := hbd (hedx (n := 2) (by norm_num) hω₁).continuousOn
  obtain ⟨C₄, hC₄⟩ := hbd (hedy (n := 2) (by norm_num) hω₁).continuousOn
  obtain ⟨C₅, hC₅⟩ := hbd (hd1 (hedx (n := 2) (by norm_num) hφc₁))
  obtain ⟨C₆, hC₆⟩ := hbd (hd1 (hedy (n := 2) (by norm_num) hφc₁))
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
      hedy (n := 2) (by norm_num) hr₁2, hedx (n := 1) (by norm_num) (hω₁.of_le (by norm_num)),
      hedy (n := 1) (by norm_num) (hω₁.of_le (by norm_num)), ?_, ?_, rfl, ?_, ?_,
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
      rw [hdx hr₁2 0 h0I, (partials_cornerChart hη hT h0
        (hr₁2.differentiableOn (by norm_num) _ (hT h0))).1, cornerChart_zero, hB₁]
      norm_num
    · change derivWithin (fun t => r₁ (T (0, t))) (Icc 0 η) 0 = 1 / 2
      rw [hdy hr₁2 0 h0I, (partials_cornerChart hη hT h0
        (hr₁2.differentiableOn (by norm_num) _ (hT h0))).2, cornerChart_zero, hA₁]
    · intro x hx
      rw [hpx x hx, abs_neg]
      exact hle (hC₅ x hx) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · intro y hy
      rw [hqy y hy]
      exact hle (hC₆ y hy) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact ⟨fun t => φ₁ (T (t, 0)), fun t => φ₁ (T (0, t)),
        hedx (n := 1) (by norm_num) (hφc₁.of_le (by norm_num)),
        hedy (n := 1) (by norm_num) (hφc₁.of_le (by norm_num)), rfl, hpx, hqy⟩
  -- the two solutions have the edge data `e`
  have hXE₁ : HasIFEdges η e X₁.r X₁.ω X₁.φ := by
    rw [hXr₁, hXω₁, hXφ₁]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hXE₂ : HasIFEdges η e X₂.r X₂.ω X₂.φ := by
    rw [hXr₂, hXω₂, hXφ₂]
    refine ⟨fun x hx => ((hE₁ x hx).2.1).symm, fun y hy => ((hE₂ y hy).2.1).symm,
      fun x hx => by
        show Real.log (Ω₂ (T (x, 0))) = Real.log (Ω₁ (T (x, 0)))
        rw [(hE₁ x hx).1],
      fun y hy => by
        show Real.log (Ω₂ (T (0, y))) = Real.log (Ω₁ (T (0, y)))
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
  have hzq : z ∈ quadrant η := ⟨⟨hz.1.1, hz.1.2.trans (min_le_left _ _)⟩,
    ⟨hz.2.1, hz.2.2.trans (min_le_left _ _)⟩⟩
  refine ⟨?_, hr, hφ⟩
  rw [← Real.exp_log (hΩpos₁ _ (hT hzq)), ← Real.exp_log (hΩpos₂ _ (hT hzq)), hω]

end CriticalCollapse.Bnc181
