module

public import CriticalCollapse.Proofs.BnChainC.CanonicalLateRadius

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set BnChainC B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2

/-- Graph node BNC09-07. The unchanged
Def. 6.1 radius and the common BNC-02 cutoff give the radial slope
lower bound and a finite characteristic span on the same retained
family. The cutoff is continuous on the compact parameter window. -/
theorem bnc0907_radial_and_span_at_actual_cutoff {n : ℕ} (hn : 4 ≤ n)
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
    ContinuousOn X (Icc εa εb) ∧
    (∀ ε ∈ Icc εa εb, X ε-uIn ≤ chart V0-uIn) ∧
    (∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
      ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p) := by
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
  obtain ⟨hCut,hContinuous⟩ :=
    bncdR_actual_cutoff_continuous hab hea hV0 hW hc hbg.1 hExt hWidth
  obtain ⟨hChart,hChartMono,_⟩ := bnc01_common_smooth (n := n) (by omega : 1 ≤ n) hStar
  refine ⟨hChart.continuous.comp_continuousOn hContinuous,fun ε hε => ?_,?_⟩
  · exact sub_le_sub_right (hChartMono.monotone (hCut hε).2) _
  · exact bncdThm_radius_at_actual_cutoff_of_bn05 hn hΛ huIn hu1 hV0 hab hJ hbg
      hExterior hW hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05

end CriticalCollapse.BnChainD
