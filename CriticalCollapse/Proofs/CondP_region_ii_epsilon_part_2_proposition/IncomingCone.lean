module

public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.RrChainD.StripSourceJets
public import CriticalCollapse.Proofs.RrChainD.TerminalTraceConvergence

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BdFam BondiConv2 Elem Gt36 RrChainC RrChainD Rrx294
open scoped ContDiff

set_option autoImplicit false

/-- The exterior radius slope gives a lower margin proportional to the
exterior width. The negative half-cone provides the other margin. -/
theorem regionIIEpsilonPart2_backgroundConeMargin {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} {Ωb rb φb : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV₀ : 0 < V₀)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hcenter : ∀ u ∈ Ico uIn 0,
      rb (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n uIn V₀) Ωb rb (u, b0VGamma n u) = 0 ∧
      φb (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n uIn V₀) rb (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    {slope : ℝ} (hSlope : 0 < slope)
    (hExt : ∀ p ∈ regionExt uIn V₀,
      slope * |p.1| ^ ((b0c n) ^ 2 + 2) ≤ partialV (regionExt uIn V₀) rb p) :
    let d := min (|uIn| / 4) (slope * |uIn| ^ ((b0c n) ^ 2 + 2) * V₀)
    0 < d ∧ ∀ V ∈ Icc (b0Vchart n (uIn / 2)) 0,
      rb (uIn, V) ∈ Icc d (rb (uIn, V₀) - d) := by
  intro d
  let s := slope * |uIn| ^ ((b0c n) ^ 2 + 2)
  have hs : 0 < s := mul_pos hSlope (Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _)
  obtain ⟨paper, hTransform, _⟩ := Prio9.bn06_backgroundChart hn huIn hV₀ hsol
  have hPaperMono := B0.b0Mono hΛ (paper.2.2.2.1.of_le (by norm_num))
    paper.2.2.2.2.2.1 (fun p hp => (paper.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hcenter u hu).1)
    (fun u hu => (hTransform (u,u) ⟨hu.1,le_rfl,hu.2⟩).trans (hcenter u hu).2.2.2)
  have hNegative := RiiEps.background_physical_radius_range_of_smooth
    (by omega : 1 ≤ n) huIn hV₀.le hsol (paper.2.2.2.1.of_le (by norm_num))
    (fun p hp => (hPaperMono p hp).2)
  have hSub : regionExt uIn V₀ ⊆ b0P n uIn V₀ :=
    fun _ hp => ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,
      hp.2.2.2⟩
  have hRay : MapsTo (fun V : ℝ => (uIn, V)) (Icc 0 V₀) (regionExt uIn V₀) :=
    fun _ hV => ⟨le_rfl, huIn, hV.1, hV.2⟩
  have hReg := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hDeriv (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      HasDerivWithinAt (fun w => rb (uIn, w))
        (partialV (regionExt uIn V₀) rb (uIn, V)) (Icc 0 V₀) V := by
    have hLine : HasDerivWithinAt (fun w : ℝ => (uIn, w))
        ((0 : ℝ), 1) (Icc 0 V₀) V :=
      (hasDerivWithinAt_const V _ uIn).prodMk (hasDerivWithinAt_id V _)
    exact (((hReg.mono hSub) _ (hRay hV)).hasFDerivWithinAt.comp_hasDerivWithinAt
      V hLine hRay)
  have hAux (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      HasDerivWithinAt (fun w => rb (uIn, w) - s * w)
        (partialV (regionExt uIn V₀) rb (uIn,V) - s) (Icc 0 V₀) V := by
    simpa only [id_eq, mul_one] using
      (hDeriv V hV).fun_sub ((hasDerivWithinAt_id V (Icc 0 V₀)).const_mul s)
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) V₀)
    (fun V hV => (hAux V hV).continuousWithinAt)
    (fun V hV => (hAux V (interior_subset hV)).mono interior_subset)
    (fun V hV => sub_nonneg.mpr (hExt (uIn,V) (hRay (interior_subset hV))))
  have hGap : s * V₀ ≤ rb (uIn, V₀) - rb (uIn, 0) := by
    have h := hMono (left_mem_Icc.mpr hV₀.le) (right_mem_Icc.mpr hV₀.le) hV₀.le
    linarith only [h]
  have hChartZero : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos (by omega : 1 ≤ n)).ne', neg_zero]
  have hChart : Continuous (b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos (by omega : 1 ≤ n)).le)).neg
  have hImage : Icc (b0Vchart n (uIn / 2)) 0 ⊆ b0Vchart n '' Icc (uIn / 2) 0 := by
    simpa only [hChartZero] using intermediate_value_Icc (a := uIn / 2) (b := 0)
      (by linarith) hChart.continuousOn
  refine ⟨lt_min (div_pos (abs_pos.mpr huIn.ne) (by norm_num)) (mul_pos hs hV₀), ?_⟩
  intro V hV
  obtain ⟨v, hv, rfl⟩ := hImage hV
  obtain ⟨hLo, hHi⟩ := hNegative v hv
  exact ⟨(min_le_left _ _).trans hLo,
    by linarith only [hHi, hGap, (show d ≤ s * V₀ from min_le_right _ _)]⟩

/-- Proposition 6.5, Step 6 (L.2760–2764). The two incoming derivative
comparisons on the strip and the first two radial scalar comparisons on the
initial slice suffice for the equal-radius conclusion. -/
theorem regionIIEpsilonPart2_incomingConeOfScalarRows
    {n : ℕ} {Λ uIn t V₀ Vε Wε ε η C B d : ℝ}
    {χ : ℝ → ℝ} {Ωb rb φb Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hut : uIn ≤ t) (ht : t < 0) (hu : -1 ≤ uIn)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hη : η ≤ 2)
    (hWeight : 0 < 2 - alphaC (b0c n) - η)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hSmall : C * ε / 2 ≤ d)
    (hW : Wε < 0) (hWidth : |Wε| ≤ 1) :
    let DB := b0P n uIn V₀
    let S₂ := strip2 uIn t Wε
    let J := Icc 0 (rb (uIn, V₀))
    let f := RiiEps.backgroundConeData n uIn V₀ rb φb
    let J₂ := fixedUSlice (bondiMap r₂ '' S₂) uIn
    let f₂ := fun ρ => φ₂ (Function.invFunOn (bondiMap r₂) S₂ (uIn, ρ))
    let K := C * ((2 - alphaC (b0c n) - η)⁻¹
      + |uIn| ^ (-1 - η) + |uIn| ^ (-2 - η) + |uIn| ^ (-20 : ℝ))
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    IsDoubleNullSolution 3 Λ S₂ Ω₂ r₂ φ₂ →
    (∀ p ∈ S₂, 0 < partialV S₂ r₂ p) →
    Icc uIn t ×ˢ Icc Vε 0 ⊆ DB →
    BijOn χ (Icc Vε 0) (Icc Wε 0) →
    0 < rb (uIn, V₀) →
    ContDiffOn ℝ 3 f J →
    (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ B) →
    (∀ V ∈ Icc Vε 0, rb (uIn, V) ∈ Icc d (rb (uIn, V₀) - d)) →
    (∀ V ∈ Icc Vε 0, ∀ i : ℕ, i ≤ 2 →
      iteratedDerivWithin i f J (rb (uIn, V)) = (BdBondi.radial DB rb)^[i] φb (uIn, V)) →
    (∀ V ∈ Icc Vε 0, r₂ (t, χ V) = rb (t, V) ∧ φ₂ (t, χ V) = (1 - ε) * φb (t, V)) →
    (∀ V ∈ Icc Vε 0,
      let x := |uIn|
      ∀ j : Fin 2,
        let q := KFamily.scalar j
        |q.value S₂ Ω₂ r₂ φ₂ (uIn, χ V) - q.scale ε * q.value DB Ωb rb φb (uIn, V)| ≤
          C * (ε * x^(-q.weight - η) + ε * |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ))) →
    (∀ u ∈ Icc uIn t, ∀ V ∈ Icc Vε 0,
      let x := |u|
      |bondiGammabar S₂ r₂ (u, χ V) - bondiGammabar DB rb (u, V)| ≤ C * ε * x^(2 - η) ∧
      |partialU S₂ φ₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)| ≤
        C * ε * x^(1 - alphaC (b0c n) - η)) →
    J₂ ⊆ J ∧ ∀ ρ ∈ J₂, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i f₂ J₂ ρ - iteratedDerivWithin i f J ρ| ≤
        (K + B * (C / 2) + B) * ε := by
  intro DB S₂ J f J₂ f₂ K hSolB hSol₂ hdRadius hSub hχ hEnd hReg hJets hMargin
    hBgIdent hTerminal hScalarRows hOrders
  have huI : uIn ∈ Icc uIn t := ⟨le_rfl, hut⟩
  have hSlice : fixedUSlice S₂ uIn = Icc Wε 0 := by
    ext w
    exact ⟨fun h => h.2.2, fun h => ⟨le_rfl, hut, h.1, h.2⟩⟩
  have hImage : J₂ = (fun w => r₂ (uIn, w)) '' Icc Wε 0 := by
    change fixedUSlice (bondiMap r₂ '' S₂) uIn = _
    rw [RiiEps.fixed_u_bondi_image uIn, hSlice]
  have hHalf : |Wε| ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hWidth (by norm_num)
  have hRadii (V : ℝ) (hV : V ∈ Icc Vε 0) :
      r₂ (uIn, χ V) ∈ J ∧ rb (uIn, V) ∈ J ∧
      |r₂ (uIn, χ V) - rb (uIn, V)| ≤ (C / 2) * ε ∧
      |φ₂ (uIn, χ V) - (1 - ε) * φb (uIn, V)| ≤ C * ε / (2 - alphaC (b0c n) - η) := by
    obtain ⟨hRadius, hScalar⟩ := strip2_terminalRadiusScalarShifts hut ht hu he.le hC hη hWeight
      (hSol₂.2.2.2.1.differentiableOn (by norm_num)) (hSolB.2.2.2.1.differentiableOn (by norm_num))
      (hSol₂.2.2.2.2.1.differentiableOn (by norm_num))
      (hSolB.2.2.2.2.1.differentiableOn (by norm_num))
      (fun _ hs => ⟨hs.1, hs.2, (hχ.mapsTo hV).1, (hχ.mapsTo hV).2⟩)
      (fun _ hs => hSub ⟨hs, hV⟩) (hTerminal V hV).1 (hTerminal V hV).2
      (fun s hs => (hOrders s hs V hV).1) (fun s hs => (hOrders s hs V hV).2)
    have hd : 0 ≤ d := (by positivity : 0 ≤ C * ε / 2).trans hSmall
    obtain ⟨hLo, hHi⟩ := hMargin V hV
    obtain ⟨hLeft, hRight⟩ := abs_le.mp hRadius
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      hRadius.trans_eq (by ring), hScalar⟩
  have hInclusion : J₂ ⊆ J := by
    rw [hImage]
    rintro ρ ⟨w, hw, rfl⟩
    obtain ⟨V, hV, rfl⟩ := hχ.surjOn hw
    exact (hRadii V hV).1
  refine ⟨hInclusion, ?_⟩
  intro ρ hρ
  rw [hImage] at hρ
  obtain ⟨w, hw, rfl⟩ := hρ
  obtain ⟨V, hV, rfl⟩ := hχ.surjOn hw
  obtain ⟨hρE, hρB, hRadius, hScalar⟩ := hRadii V hV
  apply regionIIEpsilonPart2_commonRadiusC2 hEnd hρE hρB hReg hJets hB he.le he₁ hRadius
  intro i hi
  have hMem : (uIn, χ V) ∈ S₂ := ⟨le_rfl, hut, (hχ.mapsTo hV).1, (hχ.mapsTo hV).2⟩
  have hIdent := strip2_sourceRadialJet_iterate (m := 3) hW hSol₂ hdRadius (hi.trans (by omega)) le_rfl
    (hSol₂.2.2.2.2.1.of_le (by norm_num)) hMem
  change iteratedDerivWithin i f₂ J₂ (r₂ (uIn, χ V)) = _ at hIdent
  rw [hIdent, hBgIdent V hV i hi]
  rcases i with _ | i
  · simp only [Function.iterate_zero, id_eq]
    refine hScalar.trans ?_
    rw [div_eq_mul_inv, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ he.le
    dsimp [K]
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [Real.rpow_nonneg (abs_nonneg uIn) (-1 - η),
      Real.rpow_nonneg (abs_nonneg uIn) (-2 - η), Real.rpow_nonneg (abs_nonneg uIn) (-20 : ℝ)]
  · let j : Fin 2 := ⟨i, by omega⟩
    have hRow := hScalarRows V hV j
    simp only [KFamily.value, KFamily.weight, KFamily.scale, j] at hRow
    have hPow : |uIn| ^ (-(↑i + 1) - η : ℝ) ≤ |uIn| ^ (-1 - η) + |uIn| ^ (-2 - η) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using le_add_of_nonneg_right (a := |uIn| ^ (-1 - η))
          (Real.rpow_nonneg (abs_nonneg uIn) (-2 - η))
      · rw [show -(↑(1 : ℕ) + 1) - η = -2 - η by norm_num]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg uIn) (-1 - η))
    have hRem := mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg (abs_nonneg uIn) (-20 : ℝ))
    rw [one_mul] at hRem
    have hTotal := mul_le_mul_of_nonneg_left (add_le_add hPow hRem) (mul_nonneg hC he.le)
    have hExtra : 0 ≤ C * ε * (2 - alphaC (b0c n) - η)⁻¹ := by positivity
    refine hRow.trans ?_
    dsimp [K]
    linarith only [hTotal, hExtra]

/-- The paired strip comparisons and the terminal trace give the incoming
common-radius estimate. The radius margin enters the smallness condition,
and the coefficient uses the background jet bound and the incoming time. -/
theorem regionIIEpsilonPart2_incomingConeOfStripDifferences
    {n : ℕ} {Λ uIn t V₀ Vε Wε ε η C B d : ℝ}
    {χ : ℝ → ℝ} {Ωb rb φb Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hut : uIn ≤ t) (ht : t < 0) (hu : -1 ≤ uIn)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hη : η ≤ 2)
    (hWeight : 0 < 2 - alphaC (b0c n) - η)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hSmall : C * ε / 2 ≤ d)
    (hW : Wε < 0) (hWidth : |Wε| ≤ 1) :
    let DB := b0P n uIn V₀
    let S₂ := strip2 uIn t Wε
    let J := Icc 0 (rb (uIn, V₀))
    let f := RiiEps.backgroundConeData n uIn V₀ rb φb
    let J₂ := fixedUSlice (bondiMap r₂ '' S₂) uIn
    let f₂ := fun ρ => φ₂ (Function.invFunOn (bondiMap r₂) S₂ (uIn, ρ))
    let K := C * ((2 - alphaC (b0c n) - η)⁻¹
      + |uIn| ^ (-1 - η) + |uIn| ^ (-2 - η) + |uIn| ^ (-20 : ℝ))
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    IsDoubleNullSolution 3 Λ S₂ Ω₂ r₂ φ₂ →
    (∀ p ∈ S₂, 0 < partialV S₂ r₂ p) →
    Icc uIn t ×ˢ Icc Vε 0 ⊆ DB →
    BijOn χ (Icc Vε 0) (Icc Wε 0) →
    0 < rb (uIn, V₀) →
    ContDiffOn ℝ 3 f J →
    (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ B) →
    (∀ V ∈ Icc Vε 0, rb (uIn, V) ∈ Icc d (rb (uIn, V₀) - d)) →
    (∀ V ∈ Icc Vε 0, ∀ i : ℕ, i ≤ 2 →
      iteratedDerivWithin i f J (rb (uIn, V)) = (BdBondi.radial DB rb)^[i] φb (uIn, V)) →
    (∀ V ∈ Icc Vε 0, r₂ (t, χ V) = rb (t, V) ∧ φ₂ (t, χ V) = (1 - ε) * φb (t, V)) →
    (∀ u ∈ Icc uIn t, ∀ V ∈ Icc Vε 0,
      let x := |u|
      (∀ q : KFamily,
        |q.value S₂ Ω₂ r₂ φ₂ (u, χ V) - q.scale ε * q.value DB Ωb rb φb (u, V)| ≤
          C * (ε * x^(-q.weight - η) + ε * |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ))) ∧
      |bondiGammabar S₂ r₂ (u, χ V) - bondiGammabar DB rb (u, V)| ≤ C * ε * x^(2 - η) ∧
      |partialU S₂ φ₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)| ≤
        C * ε * x^(1 - alphaC (b0c n) - η)) →
    J₂ ⊆ J ∧ ∀ ρ ∈ J₂, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i f₂ J₂ ρ - iteratedDerivWithin i f J ρ| ≤
        (K + B * (C / 2) + B) * ε := by
  intro DB S₂ J f J₂ f₂ K hSolB hSol₂ hdRadius hSub hχ hEnd hReg hJets hMargin hBgIdent hTerminal hCompare
  exact regionIIEpsilonPart2_incomingConeOfScalarRows hut ht hu he he₁ hη hWeight hC hB hSmall
    hW hWidth hSolB hSol₂ hdRadius hSub hχ hEnd hReg hJets hMargin hBgIdent hTerminal
    (fun z hz j => (hCompare uIn ⟨le_rfl,hut⟩ z hz).1 (.scalar j))
    (fun u hi z hz => (hCompare u hi z hz).2)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_incomingConeOfScalarRows
