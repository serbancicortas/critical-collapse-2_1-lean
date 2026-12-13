module

public import CriticalCollapse.Proofs.BnChainC.FullConeLapseJets
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2

/-- Graph node BNCD-THM (BNCD-CLOSE §3.2). On the fixed retained
width in the normalized exterior coordinate, the unchanged Def. 6.1
radius and the background radial monotonicity supply the complete
compact-J radial lower bound. The compact interpolation uses the
actual inverse endpoint from the same chart as the backward fields. -/
theorem bncdThm_radius_at_actual_cutoff_of_bn05 {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u,b0VGamma n u)=0 ∧
        φbg (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hExterior : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    {W : ℝ} (hW : 0 ≤ W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
    ∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
      ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  let vStar := uEps εa/4
  have hea : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hStar : vStar < 0 := by dsimp [vStar]; linarith [uEps_neg hea]
  have hSmall : uIn ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [neg_abs_le uIn],huIn⟩
  have hRange : Icc εa εb ⊆ Ioo 0 (min εStar (eps1 uIn)) := by
    intro ε hε
    have he := hJ hε
    have h := he.2
    unfold bncFamilyCutoff at h
    exact ⟨he.1,lt_min
      (h.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (h.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))⟩
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨((bn01_between_iff huIn hSmall.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1.le,uEps_neg (hRange hε).1⟩
  have hEarly (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ vStar := by
    have hm := bn01_strictAntiOn.antitoneOn hea (hRange hε).1 hε.1
    dsimp [vStar]
    linarith [uEps_neg hea]
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hbg
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW hc hbg.1 hExt hWidth
  let cone := fun ε => {p : ℝ × ℝ | p.1=uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
  let K := Icc (b0VGamma n uIn) V0
  let x := Function.invFunOn chart K
  refine bncdR_actual_common_chart_of_inputs hn (κ₁ := κ₁) (a₀ := fun t => -b0c n*Real.log (-t))
    (I := fun ε => Icc uIn (uEps ε)) (J := Jv) (χ := fun _ => chart)
    (Dmax := D) (cone := cone) (initialXi := initialXi) (initialV := initialV)
    (r := r) (Ω := Ω) (φ := φ) (Ωd := Ωd) (rd := rd) (φd := φd)
    hΛ hSmall hV0 hStar hab hW hRange hEarly hbg.1 (fun q hq => (hMono q hq).2.1)
    hExt hWidth ?_ (fun _ _ _ hξ => ⟨rfl,hξ⟩) ?_
  · obtain ⟨c₀,hc₀,hsol⟩ := hBn05
    exact ⟨c₀,hc₀,fun ε hε => ⟨Subset.rfl,hsol ε hε⟩⟩
  · intro ε hε ξ hξ
    have hn1 : 1 ≤ n := by omega
    have hNeg := b0Vchart_neg (n := n) (hc ε hε).2
    have hOrder : b0VGamma n (uEps ε) < Vcut ε := hNeg.trans_le (hCut hε).1
    have hChart : chart (b0VGamma n (uEps ε)) = uEps ε :=
      bnc01_common_centre hn1 hStar (hEarly ε hε)
    have hLocal := (bnc01_common_compact_charts hn1 hStar hOrder).1
    change IsIncrDiffeoOn 4 chart (inv ε) (Jv ε)
      (Icc (chart (b0VGamma n (uEps ε))) (X ε)) at hLocal
    rw [hChart] at hLocal
    have hLeft : b0VGamma n uIn ≤ b0VGamma n (uEps ε) := by
      have hP : StrictMonoOn (b0Vchart n) (Iio 0) :=
        strictMonoOn_of_deriv_pos (convex_Iio _) (bnc01_power_chart hn1).1.continuousOn
          (fun v hv => (bnc01_power_chart hn1).2 v
            (show v ∈ Iio (0 : ℝ) from interior_subset hv))
      exact hP.monotoneOn huIn (hc ε hε).2 (hc ε hε).1
    have hJvK : Jv ε ⊆ K := Icc_subset_Icc hLeft (hCut hε).2
    have hmem := hJvK (hLocal.mapsTo_inv hξ)
    have hInj : InjOn chart K := (bnc01_common_smooth hn1 hStar).2.1.injective.injOn
    have heq : x ξ = inv ε ξ :=
      (congrArg x (hLocal.rightInvOn hξ).symm).trans (hInj.leftInvOn_invFunOn hmem)
    change rbg (uEps ε,inv ε ξ) = rbg (uEps ε,x ξ)
    rw [heq]

end CriticalCollapse.BnChainC
