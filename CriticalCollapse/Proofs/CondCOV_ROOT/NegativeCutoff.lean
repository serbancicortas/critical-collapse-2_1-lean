module

public import CriticalCollapse.Proofs.CondCOV_ROOT.ExteriorWidth
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP Geom

set_option autoImplicit false

theorem COV_ROOT_familyThreshold_le_cutoffs
    {a b c cap mg f : ℝ} (extra : List ℝ) :
    familyThreshold a b c cap mg f extra ≤ b ∧
      familyThreshold a b c cap mg f extra ≤ cap := by
  induction extra with
  | nil =>
      unfold familyThreshold
      simp only [List.foldr_nil, min_le_iff, le_refl, true_or, or_true, and_self]
  | cons x extra ih =>
      change min x (familyThreshold a b c cap mg f extra) ≤ b ∧
        min x (familyThreshold a b c cap mg f extra) ≤ cap
      exact ⟨(min_le_right _ _).trans ih.1, (min_le_right _ _).trans ih.2⟩

/-- On the given background, the retained cone solutions and exterior radius
comparison give the inverse-radius chart and the datum identities at the
common threshold. The comparison at the seam uses the same exterior estimate,
with a coefficient depending on the selected cone. -/
theorem COV_ROOT_negative_cutoff
    (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS)
    {Λ : ℝ} (hΛ : Λ < 0) {n : ℕ} (hn : 4 ≤ n)
    {κ CE CI uIn₀ V₀ : ℝ} (huIn₀ : uIn₀ ∈ Ioo (-1 : ℝ) 0) (hV₀ : 0 < V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    {η Cd εMG εStar : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC (b0c n)) / 4)))
    (hCd : 0 < Cd) (hMG : 0 < εMG) (hStar : 0 < εStar)
    (extra : List ℝ) (hExtra : ∀ a ∈ extra, 0 < a)
    {u₁ rIn : ℝ} (hu₁ : u₁ ∈ Ioo uIn₀ 0) (hStarSmall : εStar ≤ min 1 (eps1 u₁))
    (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ) :
    let q := b0c n ^ 2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₀
    let VFlat := VSharp / 2
    let T := bnTildeV n u₁ V₀ Ωbg rbg
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε VSharp)
    let D := fun ε => kM u₁ (uEps ε) (X ε)
    let hc := b0Par_c_sq_mem n hn
    let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
    let Cc := Cd * |u₁|^(-η)
    let ε₂ := κ * VSharp * |u₁|^(2 * η) / (16 * Cd)
    let ε₃ := κ * VFlat * |u₁|^η / (8 * Cc)
    let e := familyThreshold (eps1 u₁) ε₂ ε₃ εStar εMG (1 / Real.logb 2 (1 / UF)) extra
    let ξ := fun ε => invFunOn (fun v => r ε (u₁, v)) (Icc u₁ (X ε))
    let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
    let φ₀ := initialScalar n u₁ V₀ rbg φbg
    let family := CovRootB.family d φ₀ (rbg (u₁, 0))
    rIn ∈ Ioo 0 (rbg (uIn₀, VFlat)) → rIn = rbg (u₁, VFlat) →
    (∀ ε ∈ Ioo 0 εStar,
      u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧ r ε (u₁, u₁) = 0 ∧
      (∀ v ∈ Icc u₁ (X ε), 0 < partialV (D ε) (r ε) (u₁, v))) →
    (∀ ε ∈ Ioo 0 εStar, ∀ w ∈ Icc 0 VSharp,
      |r ε (u₁, K ε (cut ε w)) - rbg (u₁, w)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) →
    0 < e ∧
    (∀ ε ∈ Ioo 0 e,
      MapsTo (ξ ε) (Icc 0 rIn) (Icc u₁ (X ε)) ∧
      (∀ ρ ∈ Icc 0 rIn, r ε (u₁, ξ ε ρ) = ρ) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 rIn)) ∧
    (∀ lam ∈ Ioo (-e) 0, ∀ ρ ∈ Icc 0 rIn, family lam ρ = φ (-lam) (u₁, ξ (-lam) ρ)) ∧
    family 0 = φ₀ ∧
    (∀ lam : ℝ, 0 ≤ lam → family lam = BpTheta2.family φ₀ (rbg (u₁, 0)) lam) ∧
    (∀ ε ∈ Ioo 0 e, rIn < r ε (u₁, X ε)) := by
  intro q κ₁ VSharp VFlat T cut X D hc UF Cc ε₂ ε₃ e ξ d φ₀ family
    hrange hrIn hCone hExterior
  have hκ := COV_ROOT_background_coefficient hn hΛ huIn₀.2 hV₀ hBg
  subst κ
  have hCE := COV_ROOT_background_exterior_constant huIn₀.2 hV₀ hBg
  have hCI : 0 < CI := hBg.2.2.2.2.2.1
  have huAbs : 0 < |u₁| := abs_pos.mpr hu₁.2.ne
  have hCc : 0 < Cc := mul_pos hCd (Real.rpow_pos_of_pos huAbs _)
  have hV₆ : V₀ ∈ Ioc 0 V₀ := ⟨hV₀, le_rfl⟩
  have hSlope (p : ℝ × ℝ) (hp : p ∈ regionExt u₁ V₀) :
      kappaLN n (b0c n) Λ / 4 * |p.1|^(q + 2) ≤ partialV (regionExt u₁ V₀) rbg p := by
    have hOld : p ∈ regionExt uIn₀ V₀ := ⟨hu₁.1.le.trans hp.1, hp.2⟩
    rw [COV_ROOT_exterior_slope_restrict hV₀ hu₁.1.le hBg hp]
    exact (hBg.2.2.1 p hOld).1
  have hWidth (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) :
      0 < VSharp ∧ 2 * VSharp ≤ T ε V₀ ∧ cut ε 0 = 0 :=
    COV_ROOT_renormalized_width huIn₀.1 hV₀ hu₁ hBg ⟨hε.1, hε.2.le.trans hStarSmall⟩
  have hZeroEdge (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) :
      |r ε (u₁, K ε 0) - rbg (u₁, 0)| ≤ Cc * ε * |u₁|^(q + 2 - η) := by
    have h := hExterior ε hε 0 ⟨le_rfl, (hWidth ε hε).1.le⟩
    rw [(hWidth ε hε).2.2] at h
    convert h using 1
    dsimp only [Cc]
    calc
      Cd * |u₁| ^ (-η) * ε * |u₁| ^ (q + 2 - η) =
          Cd * ε * (|u₁| ^ (-η) * |u₁| ^ (q + 2 - η)) := by ring
      _ = Cd * ε * |u₁| ^ (q + 2 - 2 * η) := by
        rw [← Real.rpow_add huAbs]
        congr 2
        ring
  have hCut := h_COV_CUTm n hn Λ hΛ η hη CE hCE Cd hCd Cc hCc uIn₀ huIn₀
    V₀ hV₀ V₀ hV₆ Ωbg rbg φbg hBg.1.1 u₁ hu₁
    (hrIn ▸ hrange.1) hSlope εStar hStar K Ω r φ
    (fun ε hε => ⟨(hWidth ε hε).2.1, hCone ε hε⟩) hExterior hZeroEdge
  have hThreshold : e ≤ ε₂ ∧ e ≤ εStar := COV_ROOT_familyThreshold_le_cutoffs extra
  have hInverse (ε : ℝ) (hε : ε ∈ Ioo 0 e) :
      MapsTo (ξ ε) (Icc 0 rIn) (Icc u₁ (X ε)) ∧
        (∀ ρ ∈ Icc 0 rIn, r ε (u₁, ξ ε ρ) = ρ) ∧
        ContDiffOn ℝ 3 (d ε) (Icc 0 rIn) := by
    obtain ⟨_, _, _, hMargin, _, _, _, _, _, _, _, _, _, hInv, hReach⟩ :=
      hCut ε ⟨hε.1, hε.2.trans_le hThreshold.2⟩
    obtain ⟨hSub, hMap, _, hRegularity⟩ := hReach (hε.2.le.trans hThreshold.1)
    rw [← hrIn] at hSub hMap hRegularity
    refine ⟨hMap, ?_, hRegularity⟩
    intro ρ hρ
    apply hInv.2
    exact hSub ⟨hρ.1, hρ.2.trans (le_add_of_nonneg_right hMargin.le)⟩
  have hEps := h_COV_EPS n hn Λ hΛ η hη CE hCE CI Cd Cc εMG hCI hCd hCc hMG
    uIn₀ huIn₀ V₀ hV₀ V₀ hV₆ Ωbg rbg φbg hBg rIn hrange u₁ hu₁ hrIn
    εStar hStar extra hExtra K r φ
    (fun ε hε => ⟨(hInverse ε hε).1, (hInverse ε hε).2.1⟩)
  obtain ⟨he, _, _, _, _, _, _, _, _, hNegative, hZero, hPositive⟩ := hEps
  refine ⟨he, hInverse, hNegative, hZero, hPositive, ?_⟩
  intro ε hε
  obtain ⟨_, _, _, hMargin, _, hReach, _⟩ :=
    hCut ε ⟨hε.1, hε.2.trans_le hThreshold.2⟩
  rw [hrIn]
  exact (lt_add_of_pos_right _ hMargin).trans_le (hReach (hε.2.le.trans hThreshold.1))

end CriticalCollapse.Cond
