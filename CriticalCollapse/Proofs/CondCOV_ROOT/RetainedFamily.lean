module

public import CriticalCollapse.Proofs.CondCOV_ROOT.Assembly
public import CriticalCollapse.Proofs.CondCOV_ROOT.EndpointComparison
public import CriticalCollapse.Proofs.CondCOV_ROOT.NegativeCutoff
import CriticalCollapse.Proofs.CondCOV_ROOT.Predecessors
public import CriticalCollapse.Proofs.Skel.COV_NEGFAM
public import CriticalCollapse.Proofs.Skel.COV_ROOT_exist_maximal
public import CriticalCollapse.Proofs.Skel.COV_ROOT_family_regularity
public import CriticalCollapse.Proofs.Skel.COV_ROOT_non_collapse
import CriticalCollapse.Proofs.CondCOV_ROOT.NegativeRegularity
import CriticalCollapse.Proofs.FrontierW99.CentreProfile
import CriticalCollapse.Proofs.B0ChainC.GeometricAssembly
import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP Geom

set_option autoImplicit false

/-- COV-ROOT with the admissible negative-family predecessor added by. -/
private theorem root_of_admissible_negative_family
    (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS)
    (h_COV_GAUGE : Skel.COV_GAUGE)
    (h_COV_ROOT_centre_profile : Skel.COV_ROOT_centre_profile)
    (h_COV_ROOT_family_regularity : Skel.COV_ROOT_family_regularity)
    (h_COV_ROOT_non_collapse : Skel.COV_ROOT_non_collapse)
    (h_COV_NEGFAM : Skel.COV_NEGFAM) : Skel.COV_ROOT := by
  intro Λ hΛ n hn κ CE CI
  obtain ⟨η, hη, hAdmissible⟩ := h_COV_NEGFAM Λ hΛ n hn
  obtain ⟨U, hU, W, hW, hProducer⟩ := hAdmissible κ CE CI
  refine ⟨U, hU, W, hW, ?_⟩
  intro uIn₀ huRange V₀ hWidth Ωbg rbg φbg hBg κ₁ V₆ VSharp VFlat
  have huIn₀ : uIn₀ ∈ Ioo (-1 : ℝ) 0 := ⟨(neg_lt_neg hU.2).trans_le huRange.1, huRange.2⟩
  have hV₀ := hWidth.1
  obtain ⟨r₀, hr₀, hr₀eq, hCovered⟩ :=
    COV_ROOT_covered_nonnegative h_COV_GAUGE h_COV_ROOT_centre_profile
      Λ hΛ n hn κ CE CI uIn₀ huIn₀ V₀ hV₀ Ωbg rbg φbg hBg
  refine ⟨r₀, hr₀, hr₀eq, ?_⟩
  intro rIn hrIn
  obtain ⟨u₁, hu₁, hRadius, hv, hvCut, hPlusReg, hPlusMax, hPositive, hNaked, hCentre⟩ :=
    hCovered rIn hrIn
  change rbg (u₁, VFlat) = rIn at hRadius
  subst rIn
  let R := rbg (u₁, VFlat)
  let φ₀ := initialScalar n u₁ V₀ rbg φbg
  let vStar := gaugeF u₁ rbg 0
  let ρStar := rbg (u₁, 0)
  have hR₀ : R ∈ Ioo 0 (rbg (uIn₀, VFlat)) := hr₀eq ▸ hrIn
  obtain ⟨Cd, hCd, εMG, hMG, εStar, hStar, extra, hExtra, Kraw, Ω, r, φ,
      hConeRaw, hEndpoints, hBound, hPointwise, hDev⟩ :=
    hProducer uIn₀ huRange V₀ hWidth Ωbg rbg φbg hBg u₁ hu₁
  obtain ⟨K, hSeam, hCut, hExterior⟩ := COV_ROOT_negative_exterior_rechart
    huIn₀.1 hV₀ hu₁ hBg hStar.2 Kraw Ω r φ
    (fun ε hε => by
      obtain ⟨ha, hb, hx, hSol, _, hSlope⟩ := hConeRaw ε hε
      exact ⟨ha, hb, hx, hSol, hSlope⟩) hEndpoints
  have hCone (ε : ℝ) (hε : ε ∈ Ioo 0 εStar) :
      let x := K ε (Function.invFunOn (bnTildeV n u₁ V₀ Ωbg rbg ε) (Icc 0 V₀) VSharp)
      let D := kM u₁ (uEps ε) x
      u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < x ∧
      IsDoubleNullSolution 3 Λ D (Ω ε) (r ε) (φ ε) ∧ r ε (u₁, u₁) = 0 ∧
      (∀ v ∈ Icc u₁ x, 0 < partialV D (r ε) (u₁, v)) := by
    dsimp only
    rw [hSeam ε, hCut ε]
    exact hConeRaw ε hε
  simp only [← hCut] at hBound hPointwise hDev
  let T := bnTildeV n u₁ V₀ Ωbg rbg
  let X := fun ε => K ε (Function.invFunOn (T ε) (Icc 0 V₀) VSharp)
  let ξ := fun ε => Function.invFunOn (fun v => r ε (u₁, v)) (Icc u₁ (X ε))
  let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
  let F := CovRootB.family d φ₀ ρStar
  let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
  let Cc := Cd * |u₁|^(-η)
  let hc := b0Par_c_sq_mem n hn
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
  let e := familyThreshold (eps1 u₁) (κ * VSharp * |u₁|^(2 * η) / (16 * Cd))
    (κ * VFlat * |u₁|^η / (8 * Cc)) εStar εMG (1 / Real.logb 2 (1 / UF)) extra
  obtain ⟨he, hInverse, _, hZero, hPlus, _⟩ :=
    COV_ROOT_negative_cutoff h_COV_CUTm h_COV_EPS hΛ hn huIn₀ hV₀ hBg hη hCd hMG hStar.1
      extra hExtra hu₁ hStar.2 K Ω r φ hR₀ rfl hCone hExterior
  change 0 < e at he
  change (∀ ε ∈ Ioo 0 e, MapsTo (ξ ε) (Icc 0 R) (Icc u₁ (X ε)) ∧
    (∀ ρ ∈ Icc 0 R, r ε (u₁, ξ ε ρ) = ρ) ∧ ContDiffOn ℝ 3 (d ε) (Icc 0 R)) at hInverse
  change F 0 = φ₀ at hZero
  change (∀ lam : ℝ, 0 ≤ lam → F lam = BpTheta2.family φ₀ ρStar lam) at hPlus
  have hGaugeRadius (V : ℝ) : gaugeF u₁ rbg V / 2 = rbg (u₁, V) := by unfold gaugeF; ring
  have hρ : 0 < ρStar := by
    change 0 < rbg (u₁, 0)
    rw [← hGaugeRadius 0]
    exact half_pos hv
  have hρCut : ρStar < R := by
    change rbg (u₁, 0) < rbg (u₁, VFlat)
    rw [← hGaugeRadius 0]
    linarith only [hvCut]
  have hReg (lam : ℝ) (hlam : lam ∈ Ioc (-e) 0) : ContDiffOn ℝ 3 (φMinus lam) (Icc 0 R) := by
    rcases lt_or_eq_of_le hlam.2 with hlt | rfl
    · have hε : -lam ∈ Ioo 0 e := ⟨neg_pos.mpr hlt, by linarith [hlam.1]⟩
      simpa only [φMinus, ite_eq_left hlt] using (hInverse (-lam) hε).2.2
    · have hZeroReg := (hPlusReg e he).1 0 ⟨le_rfl, he⟩
      have hAtZero : Bpx292.phiLam φ₀ vStar 0 = φ₀ := by
        funext ρ
        simp [Bpx292.phiLam]
      rw [show φMinus 0 = φ₀ by funext ρ; simp [φMinus], ← hAtZero]
      exact hZeroReg
  have hNegDev (lam : ℝ) (hlam : lam ∈ Ioo (-e) 0) :
      ∃ ΩT rT ψT : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R (F lam) (domainOfDependence R) ΩT rT ψT := by
    have hEq : F lam = d (-lam) := by funext ρ; exact ite_eq_left hlam.2
    rw [hEq]
    exact hDev lam hlam
  have hNegMax (lam : ℝ) (hlam : lam ∈ Ioo (-e) 0) :
      (∃ (D : Set (ℝ × ℝ)) (ΩT rT ψT : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ R (F lam) D ΩT rT ψT) ∧
      ∀ D ΩT rT ψT, IsMaximalDevelopment 3 Λ R (F lam) D ΩT rT ψT →
        D = domainOfDependence R := by
    obtain ⟨ΩT, rT, ψT, hTriangle⟩ := hNegDev lam hlam
    obtain ⟨hMax, hAll⟩ := COV_ROOT_full_triangle_maximal hTriangle
    exact ⟨⟨_, ΩT, rT, ψT, hMax⟩, hAll⟩
  have hNonnegative (lam : ℝ) (hlam : 0 ≤ lam) : F lam = Bpx292.phiLam φ₀ vStar lam := by
    rw [hPlus lam hlam]
    funext ρ
    simp [BpTheta2.family, Bpx292.phiLam, vStar, hGaugeRadius, ρStar]
  refine ⟨e, he, F, ?_, ?_, ?_, h_COV_ROOT_non_collapse hNegMax, ?_, ?_⟩
  · exact h_COV_ROOT_family_regularity d φ₀ he hρ hρCut
      ⟨hReg, hBound, COV_ROOT_negative_norm_continuity hR₀.1 hReg hBound hPointwise⟩
  · intro lam hlam
    by_cases hlt : lam < 0
    · exact (hNegMax lam ⟨hlam.1, hlt⟩).1
    · rw [hNonnegative lam (le_of_not_gt hlt)]
      exact hPlusMax lam
  · rw [hZero]
    exact hNaked
  · intro lam hlam
    rw [hNonnegative lam hlam.1.le]
    exact hPositive lam hlam.1
  · rw [hZero]
    exact hCentre

/-- The gauge with the fourth-order model radius required by the root. -/
theorem COV_ROOT_background_gauge : Skel.COV_GAUGE := by
  intro n hn Λ hΛ κ CE CI uIn V₀ Ω r φ hBg VFlat hVFlat u₁ hu₁
  obtain ⟨hChart, hImages, ⟨hLapse, _, hScalar⟩, hProfile⟩ :=
    FrontierS2.covGauge hn hΛ hBg hVFlat hu₁
  have hV₀ := hVFlat.1.trans hVFlat.2
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn hu₁ hV₀ hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV₀ hBg.1 hBg.2.2.1 hu₁
  obtain ⟨_, _, _, ⟨_, hRadius, _, _, _⟩⟩ := b0Gauge_fromSolution_of_inputs hn hΛ hu₁.2
    ⟨hVFlat.1, hVFlat.2.le⟩ hSol hExt
  exact ⟨hChart, hImages, ⟨hLapse, hRadius, hScalar⟩, hProfile⟩

/-- Conditional COV-ROOT for the dependency graph. The gauge
and centre profile apply to the original fields of the selected cone. -/
theorem COV_ROOT_of_am163_skel
    (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS)
    (h_COV_ROOT_family_regularity : Skel.COV_ROOT_family_regularity)
    (h_COV_ROOT_non_collapse : Skel.COV_ROOT_non_collapse)
    (h_COV_NEGFAM : Skel.COV_NEGFAM) : Skel.COV_ROOT := by
  apply root_of_admissible_negative_family h_COV_CUTm h_COV_EPS COV_ROOT_background_gauge
    FrontierW99.covRootCentreProfile h_COV_ROOT_family_regularity
    h_COV_ROOT_non_collapse h_COV_NEGFAM

/-- Join the nonpositive norm-continuous data to the positive family. -/
private theorem root_family_join : Skel.COV_ROOT_family_regularity := by
  intro eps rIn rhoStar negativeDatum phiZero heps hrho hcut phiMinus hnegative
  obtain ⟨hSmooth, ⟨M, hBound⟩, hContinuous⟩ := hnegative
  have hSame : ∀ lam ∈ Ioc (-eps) 0,
      CovRootB.family negativeDatum phiZero rhoStar lam = phiMinus lam := by
    intro lam hlam
    funext ρ
    rcases lt_or_eq_of_le hlam.2 with hlt | rfl
    · simp [CovRootB.family, phiMinus, hlt]
    · simp [CovRootB.family, BpTheta2.family, phiMinus]
  have hZero : ContDiffOn ℝ 3 phiZero (Icc 0 rIn) := by
    simpa [phiMinus] using hSmooth 0 ⟨neg_lt_zero.mpr heps, le_rfl⟩
  refine CovRootB.covRoot_familyRegularity_fromNegative_of_inputs
    negativeDatum phiZero heps hrho hcut hZero ⟨?_, ⟨M, ?_⟩, ?_⟩
  · intro lam hlam
    rw [hSame lam hlam]
    exact hSmooth lam hlam
  · intro lam hlam k hk ρ hρ
    rw [hSame lam hlam]
    exact (YClass.abs_le_ckNorm (hSmooth lam hlam) hk hρ).trans (hBound lam hlam)
  · intro k hk lam₀ hlam₀
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [(tendsto_order.mp (hContinuous lam₀ hlam₀)).2 δ hδ,
      self_mem_nhdsWithin] with lam hNorm hlam
    intro ρ hρ
    have hSmoothAt (l : ℝ) (hl : l ∈ Ioc (-eps) 0) :
        ContDiffOn ℝ 2 (phiMinus l) (Icc 0 rIn) :=
      (hSmooth l hl).of_le (by norm_num)
    have hJet := YClass.abs_le_ckNorm
      ((hSmoothAt lam hlam).sub (hSmoothAt lam₀ hlam₀)) hk hρ
    change |iteratedDerivWithin k (phiMinus lam - phiMinus lam₀) (Icc 0 rIn) ρ| ≤
      YClass.ckNorm 2 rIn (phiMinus lam - phiMinus lam₀) at hJet
    rw [iteratedDerivWithin_sub (n := k) hρ (uniqueDiffOn_Icc (hrho.trans hcut))
      (((hSmoothAt lam hlam).of_le (by exact_mod_cast hk)) ρ hρ)
      (((hSmoothAt lam₀ hlam₀).of_le (by exact_mod_cast hk)) ρ hρ)] at hJet
    rw [hSame lam hlam, hSame lam₀ hlam₀, Real.dist_eq, abs_sub_comm]
    exact hJet.trans_lt hNorm

/-- On an admissible background, the negative-family producer alone suffices.
Its full-domain developments give each negative datum's smoothness, and its
pointwise limits and common third-order bound give second-order continuity. -/
theorem COV_ROOT_of_negfam (negative : Skel.COV_NEGFAM) : Skel.COV_ROOT := by
  apply COV_ROOT_from_admissible_negative_data COV_ROOT_background_gauge
    FrontierW99.covRootCentreProfile root_family_join
    (fun h lam hl D Ω r ψ hm hs => hs ((h lam hl).2 D Ω r ψ hm))
  intro Λ hΛ n hn κ CE CI
  obtain ⟨η, _, backgrounds⟩ := negative Λ hΛ n hn
  obtain ⟨U,hU,W,hW,cones⟩ := backgrounds κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg κ₁ VFlat u hu R f
  obtain ⟨Cd,hCd,mg,hmg,star,hstar,extra,hextra,K,Ω,r,φ,_,_,bound,limits,develops⟩ :=
    cones a ha V₀ hV Ωb rb φb bg u hu
  have ha₁ := (neg_lt_neg hU.2).trans_le ha.1
  let S := min (κ₁ * V₀ / 2) V₀
  have hS : 0 < S := (COV_ROOT_renormalized_width ha₁ hV.1 hu bg hstar).1
  have flat : VFlat ∈ Ioc 0 V₀ := ⟨half_pos hS,(half_lt_self hS).le.trans (min_le_right _ _)⟩
  have pos := bg.2.2.2.1.2 (u,VFlat) ⟨hu.1.le,hu.2,flat.1.le,flat.2⟩
  have hR : 0 < R := pos.2.2.trans_le (pos.2.1.trans pos.1)
  have hκ : 0 < κ := by
    have slope := (bg.2.2.1 (a,0) ⟨le_rfl,ha.2,le_rfl,hV.1.le⟩).2
    have := pos_of_mul_pos_left slope (by positivity)
    linarith
  let Cc := Cd * |u| ^ (-η)
  have hCc : 0 < Cc := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  have hc := b0Par_c_sq_mem n hn
  have hUF := CovRootB.covEps_r1fThreshold hΛ (hc.2 hc.1).1 (hc.2 hc.1).2
  obtain ⟨h₁,h₂,h₃,hF⟩ := CovRootB.covEps_thresholds (eta := η) (ha₁.trans hu.1) hu.2
    hUF.1 hUF.2 hκ hS flat.1 hCd hCc
  have he := (bnDef_threshold h₁ h₂ h₃ hstar.1 hmg hF hextra).1
  let X := fun ε => K ε (Function.invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) S)
  let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
  refine ⟨_,he,d,bound,?_,develops⟩
  apply COV_ROOT_negative_norm_continuity hR _ bound limits
  intro lam hl
  rcases lt_or_eq_of_le hl.2 with hneg | rfl
  · obtain ⟨ΩT,rT,ψT,dev⟩ := develops lam ⟨hl.1,hneg⟩
    simpa only [ite_eq_left hneg,Nat.cast_ofNat] using B0ChainC.development_radialDatum_contDiffOn dev
  · have sol := CovRootA.covRestrictDerived_sol_of_inputs hn ⟨hu.1.le,hu.2⟩ hV.1 bg.1
    have ext := B0Univ.b0Extpos_restrict hV.1 bg.1 bg.2.2.1 ⟨hu.1.le,hu.2⟩
    have smooth := (b0Data_fromSolution_of_inputs hn hΛ hu.2 flat sol ext).2.1
    have radius : gaugeF u rb VFlat / 2 = R := by unfold gaugeF R; ring
    simpa only [lt_self_iff_false,ite_false,radius] using smooth

/-- The covering assembly on the actual inverse-radius data of the retained
cones. The producer must supply the negative cone solutions and exterior
endpoint comparisons, the uniform third-order norm and pointwise parameter
limits on their radial data, and the classical full-triangle developments. -/
theorem COV_ROOT_from_retained_negative_family
    (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS)
    (h_COV_GAUGE : Skel.COV_GAUGE)
    (h_COV_ROOT_centre_profile : Skel.COV_ROOT_centre_profile)
    (h_COV_ROOT_exist_maximal : Skel.COV_ROOT_exist_maximal)
    (h_COV_ROOT_family_regularity : Skel.COV_ROOT_family_regularity)
    (h_COV_ROOT_non_collapse : Skel.COV_ROOT_non_collapse)
    (hNegative : ∀ (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n),
      ∃ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC (b0c n)) / 4)),
      ∀ κ CE CI : ℝ, ∀ uIn₀ ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0,
      ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
      let q := b0c n ^ 2
      let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
      let VSharp := min (κ₁ * V₀ / 2) V₀
      let VFlat := VSharp / 2
      ∀ u₁ ∈ Ioo uIn₀ 0,
      let R := rbg (u₁, VFlat)
      let T := bnTildeV n u₁ V₀ Ωbg rbg
      let cut := fun ε w => Function.invFunOn (T ε) (Icc 0 V₀) w
      ∃ Cd > 0, ∃ εMG > 0, ∃ εStar ∈ Ioc 0 (min 1 (eps1 u₁)),
      ∃ extra : List ℝ, (∀ a ∈ extra, 0 < a) ∧
      ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
      let X := fun ε => K ε (cut ε VSharp)
      let Cc := Cd * |u₁|^(-η)
      let hc := b0Par_c_sq_mem n hn
      let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
      let e := familyThreshold (eps1 u₁) (κ * VSharp * |u₁|^(2 * η) / (16 * Cd))
        (κ * VFlat * |u₁|^η / (8 * Cc)) εStar εMG (1 / Real.logb 2 (1 / UF)) extra
      let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
      let φ₀ := initialScalar n u₁ V₀ rbg φbg
      let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
      (∀ ε ∈ Ioo 0 εStar,
        u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
        IsDoubleNullSolution 3 Λ (kM u₁ (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
        r ε (u₁, u₁) = 0 ∧
        (∀ v ∈ Icc u₁ (X ε), 0 < partialV (kM u₁ (uEps ε) (X ε)) (r ε) (u₁, v))) ∧
      (∀ ε ∈ Ioo 0 εStar,
        |r ε (u₁, K ε 0) - rbg (u₁, 0)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η) ∧
        |r ε (u₁, X ε) - rbg (u₁, VSharp)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (φMinus lam) ≤ M) ∧
      (∀ lam₀ ∈ Ioc (-e) 0, ∀ ρ ∈ Icc 0 R,
        Tendsto (fun lam => φMinus lam ρ) (𝓝[Ioc (-e) 0] lam₀) (𝓝 (φMinus lam₀ ρ))) ∧
      (∀ lam ∈ Ioo (-e) 0, ∃ ΩT rT ψT : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R (d (-lam)) (domainOfDependence R) ΩT rT ψT)) :
    Skel.COV_ROOT := by
  -- Keep the earlier entry point. The sign-wise proof above supplies maximality.
  clear h_COV_ROOT_exist_maximal
  apply root_of_admissible_negative_family h_COV_CUTm h_COV_EPS h_COV_GAUGE
    h_COV_ROOT_centre_profile h_COV_ROOT_family_regularity h_COV_ROOT_non_collapse
  intro Λ hΛ n hn
  obtain ⟨η, hη, hFamily⟩ := hNegative Λ hΛ n hn
  refine ⟨η, hη, ?_⟩
  intro κ CE CI
  refine ⟨1 / 2, by norm_num, 1, by norm_num, ?_⟩
  intro uIn₀ hu V₀ hV
  exact hFamily κ CE CI uIn₀ ⟨by linarith [hu.1], hu.2⟩ V₀ hV.1

/-- Each of the seven interfaces in the conditional covering argument can already be
instantiated. Closing that implication would therefore prove the root outright. -/
theorem COV_ROOT_seven_iff :
    (Skel.COV_CUTm → Skel.COV_EPS → Skel.COV_GAUGE → Skel.COV_ROOT_centre_profile →
      Skel.COV_ROOT_exist_maximal → Skel.COV_ROOT_family_regularity →
      Skel.COV_ROOT_non_collapse → Skel.COV_ROOT) ↔ Skel.COV_ROOT := by
  constructor
  · intro assemble
    exact assemble COV_ROOT_cutoff_interface COV_ROOT_epsilon_interface COV_ROOT_background_gauge
      FrontierW99.covRootCentreProfile COV_ROOT_maximal_interface root_family_join
      (fun h lam hl D Ω r ψ hm singular => singular ((h lam hl).2 D Ω r ψ hm))
  · exact fun root _ _ _ _ _ _ _ => root

end CriticalCollapse.Cond
