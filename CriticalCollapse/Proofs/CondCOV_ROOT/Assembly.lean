module

public import CriticalCollapse.Proofs.CondCOV_ROOT.Main
public import CriticalCollapse.Proofs.Skel.COV_ROOT_family_regularity
public import CriticalCollapse.Proofs.Skel.COV_ROOT_non_collapse
import CriticalCollapse.Proofs.B0ChainC.GeometricAssembly
import CriticalCollapse.Proofs.CondCOV_ROOT.BackgroundCoefficient
import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0x287 B0ChainB Elem FrontierBP

set_option autoImplicit false

/-- A classical full-triangle development is maximal and determines the
domain of every maximal development of the same datum. -/
theorem COV_ROOT_full_triangle_maximal {Λ rIn : ℝ} {datum : ℝ → ℝ}
    {ΩT rT ψT : ℝ × ℝ → ℝ}
    (hT : IsDevelopment 3 Λ rIn datum (domainOfDependence rIn) ΩT rT ψT) :
    IsMaximalDevelopment 3 Λ rIn datum (domainOfDependence rIn) ΩT rT ψT ∧
      ∀ D Ω r ψ, IsMaximalDevelopment 3 Λ rIn datum D Ω r ψ →
        D = domainOfDependence rIn := by
  constructor
  · exact ⟨hT, fun _ _ _ _ hDev hSub _ _ _ => Subset.antisymm hDev.2.1 hSub⟩
  · intro D Ω r ψ hMax
    have hSub := hMax.1.2.1
    have hAgree := (GtCore148.gt19 hMax.1).1 hT
    have hFields (p : ℝ × ℝ) (hp : p ∈ D) :
        r p = rT p ∧ Ω p = ΩT p ∧ ψ p = ψT p := by
      simpa only [GtMisc.fieldTuple, Prod.mk.injEq] using hAgree ⟨hp, hSub hp⟩
    exact (hMax.2 _ ΩT rT ψT hT hSub
      (fun p hp => (hFields p hp).2.1)
      (fun p hp => (hFields p hp).1)
      (fun p hp => (hFields p hp).2.2)).symm

/-- Complete the covering assembly once the negative data on the selected
cone have the norm estimates and full-triangle developments used in COVERING §5. -/
theorem COV_ROOT_from_admissible_negative_data
    (h_COV_GAUGE : Skel.COV_GAUGE)
    (h_COV_ROOT_centre_profile : Skel.COV_ROOT_centre_profile)
    (h_COV_ROOT_family_regularity : Skel.COV_ROOT_family_regularity)
    (h_COV_ROOT_non_collapse : Skel.COV_ROOT_non_collapse)
    (hNegative : ∀ (Λ : ℝ), Λ < 0 → ∀ (n : ℕ), 4 ≤ n →
      ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0 : ℝ) 1, ∃ W > (0 : ℝ),
      ∀ uIn₀ ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) W,
      ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
      let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
      let VFlat := min (κ₁ * V₀ / 2) V₀ / 2
      ∀ u₁ ∈ Ioo uIn₀ 0,
      let rIn := rbg (u₁, VFlat)
      let φ₀ := initialScalar n u₁ V₀ rbg φbg
      ∃ ε > 0, ∃ d : ℝ → ℝ → ℝ,
        let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
        (∃ M, ∀ lam ∈ Ioc (-ε) 0, YClass.ckNorm 3 rIn (φMinus lam) ≤ M) ∧
        (∀ lam₀ ∈ Ioc (-ε) 0,
          Tendsto (fun lam => YClass.ckNorm 2 rIn (φMinus lam - φMinus lam₀))
            (𝓝[Ioc (-ε) 0] lam₀) (𝓝 0)) ∧
        (∀ lam ∈ Ioo (-ε) 0, ∃ Ω r ψ : ℝ × ℝ → ℝ,
          IsDevelopment 3 Λ rIn (d (-lam)) (domainOfDependence rIn) Ω r ψ)) :
    Skel.COV_ROOT := by
  intro Λ hΛ n hn κ CE CI
  obtain ⟨U, hU, W, hW, cones⟩ := hNegative Λ hΛ n hn κ CE CI
  refine ⟨U, hU, W, hW, ?_⟩
  intro uIn₀ huRange V₀ hWidth Ωbg rbg φbg hBg κ₁ V₆ VSharp VFlat
  have huIn₀ : uIn₀ ∈ Ioo (-1 : ℝ) 0 := ⟨(neg_lt_neg hU.2).trans_le huRange.1, huRange.2⟩
  have hV₀ := hWidth.1
  obtain ⟨r₀, hr₀, hr₀eq, hCovered⟩ :=
    COV_ROOT_covered_nonnegative h_COV_GAUGE h_COV_ROOT_centre_profile
      Λ hΛ n hn κ CE CI uIn₀ huIn₀ V₀ hV₀ Ωbg rbg φbg hBg
  refine ⟨r₀, hr₀, hr₀eq, ?_⟩
  intro rIn hrIn
  obtain ⟨u₁, hu₁, hRadius, hvStar, hvStarCut, hReg, hMax, hPositive, hNaked, hCentre⟩ :=
    hCovered rIn hrIn
  obtain ⟨ε, hε, d, hBound, hContinuous, hDev⟩ :=
    cones uIn₀ huRange V₀ hWidth Ωbg rbg φbg hBg u₁ hu₁
  change rbg (u₁, VFlat) = rIn at hRadius
  rw [hRadius] at hBound hContinuous hDev
  let φ₀ := initialScalar n u₁ V₀ rbg φbg
  let ρStar := rbg (u₁, 0)
  let φ := CovRootB.family d φ₀ ρStar
  have hStarEq : gaugeF u₁ rbg 0 / 2 = ρStar := by unfold gaugeF ρStar; ring
  have hρStar : 0 < ρStar := by linarith
  have hρStarCut : ρStar < rIn := by linarith
  have hZero : φ 0 = φ₀ := by
    funext ρ
    simp [φ, CovRootB.family, BpTheta2.family]
  have hNonnegative (lam : ℝ) (hlam : 0 ≤ lam) :
      φ lam = Bpx292.phiLam φ₀ (gaugeF u₁ rbg 0) lam := by
    funext ρ
    simp [φ, CovRootB.family, BpTheta2.family, Bpx292.phiLam, not_lt.mpr hlam, hStarEq]
  have hNegMax (lam : ℝ) (hlam : lam ∈ Ioo (-ε) 0) :
      (∃ (D : Set (ℝ × ℝ)) (Ω r ψ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω r ψ) ∧
      ∀ D Ω r ψ, IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω r ψ →
        D = domainOfDependence rIn := by
    obtain ⟨Ω, r, ψ, hTriangle⟩ := hDev lam hlam
    have hDatum : φ lam = d (-lam) := by
      funext ρ
      exact ite_eq_left hlam.2
    rw [← hDatum] at hTriangle
    obtain ⟨hMaxT, hAll⟩ := COV_ROOT_full_triangle_maximal hTriangle
    exact ⟨⟨_, Ω, r, ψ, hMaxT⟩, hAll⟩
  refine ⟨ε, hε, φ, ?_, ?_, ?_, h_COV_ROOT_non_collapse hNegMax, ?_, ?_⟩
  · apply h_COV_ROOT_family_regularity d φ₀ hε hρStar hρStarCut
    refine ⟨?_, hBound, hContinuous⟩
    intro lam hlam
    rcases lt_or_eq_of_le hlam.2 with hlt | rfl
    · obtain ⟨Ω, r, ψ, hTriangle⟩ := hDev lam ⟨hlam.1, hlt⟩
      simpa only [ite_eq_left hlt, Nat.cast_ofNat] using
        B0ChainC.development_radialDatum_contDiffOn hTriangle
    · simp only [lt_self_iff_false, ite_false]
      rw [← hZero, hNonnegative 0 le_rfl]
      exact (hReg ε hε).1 0 ⟨le_rfl, hε⟩
  · intro lam hlam
    by_cases hlt : lam < 0
    · exact (hNegMax lam ⟨hlam.1, hlt⟩).1
    · rw [hNonnegative lam (le_of_not_gt hlt)]
      exact hMax lam
  · rw [hZero]
    exact hNaked
  · intro lam hlam
    rw [hNonnegative lam hlam.1.le]
    exact hPositive lam hlam.1
  · rw [hZero]
    exact hCentre

/-- Complete the covering assembly once the negative data on the selected
cone have the norm estimates and full-triangle developments used in COVERING §5. -/
theorem COV_ROOT_from_covered_negative_data
    (h_COV_GAUGE : Skel.COV_GAUGE)
    (h_COV_ROOT_centre_profile : Skel.COV_ROOT_centre_profile)
    (h_COV_ROOT_family_regularity : Skel.COV_ROOT_family_regularity)
    (h_COV_ROOT_non_collapse : Skel.COV_ROOT_non_collapse)
    (hNegative : ∀ (Λ : ℝ), Λ < 0 → ∀ (n : ℕ), 4 ≤ n →
      ∀ κ CE CI : ℝ, ∀ uIn₀ ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0,
      ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
      let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
      let VFlat := min (κ₁ * V₀ / 2) V₀ / 2
      ∀ u₁ ∈ Ioo uIn₀ 0,
      let rIn := rbg (u₁, VFlat)
      let φ₀ := initialScalar n u₁ V₀ rbg φbg
      ∃ ε > 0, ∃ d : ℝ → ℝ → ℝ,
        let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
        (∃ M, ∀ lam ∈ Ioc (-ε) 0, YClass.ckNorm 3 rIn (φMinus lam) ≤ M) ∧
        (∀ lam₀ ∈ Ioc (-ε) 0,
          Tendsto (fun lam => YClass.ckNorm 2 rIn (φMinus lam - φMinus lam₀))
            (𝓝[Ioc (-ε) 0] lam₀) (𝓝 0)) ∧
        (∀ lam ∈ Ioo (-ε) 0, ∃ Ω r ψ : ℝ × ℝ → ℝ,
          IsDevelopment 3 Λ rIn (d (-lam)) (domainOfDependence rIn) Ω r ψ)) :
    Skel.COV_ROOT := by
  apply COV_ROOT_from_admissible_negative_data h_COV_GAUGE h_COV_ROOT_centre_profile
    h_COV_ROOT_family_regularity h_COV_ROOT_non_collapse
  intro Λ hΛ n hn κ CE CI
  refine ⟨1 / 2, by norm_num, 1, by norm_num, ?_⟩
  intro a ha V₀ hV
  exact hNegative Λ hΛ n hn κ CE CI a ⟨by linarith [ha.1], ha.2⟩ V₀ hV.1

end CriticalCollapse.Cond
