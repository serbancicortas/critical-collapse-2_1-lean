module

public import CriticalCollapse.Proofs.BnChainD.FullBoundsFromConditionD
public import CriticalCollapse.Proofs.BnChainC.PhysicalChartNorm

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open MeasureTheory BnChainD Set Filter Topology B0 B0x287 BnChainA BnChainB BnChainC Bnc181
  B03265 DoubleNull Elem Gcc258 Geom GGGou2 NCData


/-- BN-05f on the full retained family, including its closed corner.
The physical change of coordinates and its inverse are bounded on
the intervals starting at the second-strip interface. -/
theorem bn05f {n : ℕ} (hn : 4 ≤ n)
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
    (hCurveCone :
      let U := ((2 : ℝ)^(33/20 : ℝ)*curveCoeffEps (b0c n) Λ 0)^(-4/7 : ℝ)
      uIn ∈ Ico (-(min 1 U)) 0)
    (hCurveRange :
      εb ≤ min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)},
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
    let cone := fun e => {p : ℝ × ℝ | p.1 = uEps e ∧ p.2 ∈ Icc (uEps e) (X e)}
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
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

    let J := Icc εa εb
    let S := fun i ε => bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    ∀ (_hBncD : (∃ δ > 0, (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (δ ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K))) ∧
      AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      (∀ ε ∈ J, |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |uEps ε| ≤ U → U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧
          U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)))),
    ∃ B > 0,
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)) ≤ B ∧
      B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (D ε) (r ε) p) ∧
      ∀ ε ∈ Icc εa εb,
        let Vε := coordV n (vCurveEps (b0c n) Λ ε (uEps ε))
        let F := fun V => ∫ t in (0 : ℝ)..V,
          (2*|uEps ε|^(b0c n^2)/(Ω2 (uEps ε,t)/partialV (b0P n uIn V0) rbg (uEps ε,t)))^(ε*(2-ε))
        let I := Icc Vε V0
        let Jv := Icc (F Vε) (F V0)
        let G := Function.invFunOn F I
        sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ V ∈ I, x = |iteratedDerivWithin j F I V|} +
          sSup {x : ℝ | ∃ j ≤ (4 : ℕ), ∃ w ∈ Jv, x = |iteratedDerivWithin j G Jv w|} ≤ B := by
  intro κ₁ Ω r φ Dmax Vcut Oold chart X Jv toXi D Dv Ωv rv φv cone initialXi initialV inv Ωd rd φd
    hBn05 J S ω hD
  obtain ⟨B,hB,hFields,_⟩ := bn05f_at_retained_cutoff_of_full_bncD hn hΛ huIn hu1 hV0 hab hJ
    hbg hExterior hCurveCone hCurveRange hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) (Dmax := Dmax) hBn05 hD
  obtain ⟨A,hA,hCharts⟩ := bn05f_full_physical_chart_norm hn hΛ huIn hu1 hV0 hab hJ
    hbg hExterior hCurveCone hCurveRange
  let M := max A B
  have hBM : B ≤ M := le_max_right _ _
  have hM : 0 < M := hB.trans_le hBM
  refine ⟨M,hM,?_,?_⟩
  · intro ε hε p hp
    obtain ⟨hSum,hΩ,hr⟩ := hFields ε hε p hp
    have hLower := (inv_le_inv₀ hM hB).mpr hBM
    exact ⟨hSum.trans hBM,hLower.trans hΩ,hLower.trans hr⟩
  · intro ε hε
    exact (hCharts ε hε).2.2.2.trans (le_max_left _ _)

end CriticalCollapse.FrontierBNC
