module

public import CriticalCollapse.Proofs.BnChainC.CanonicalOutgoingSteps
public import CriticalCollapse.Proofs.BnChainC.ClosedFirstRows
public import CriticalCollapse.Proofs.BnChainC.ReviewedCurveOrder

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2 NCData

/-- Graph nodes BNC-08#steps-1-3 and BNC-08#step-4
. On the actual retained polygon, the pure
outgoing radius, scalar and log-lapse rows follow from BN-05 and the
full qualified BNCD-Z conclusion stated on the six closed pieces.
The bounds use the ambient within-domain derivatives everywhere,
including the near-centre region. -/
theorem bnc08_steps14_from_one_sided_rows_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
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

    ∀ {H5 H6 : Prop}
      (_hBncdZ :
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb,
          let S := bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ i : Fin 6,
          let S := bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
          ∀ p ∈ S,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    H5 → H6 →
    ∃ K > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
      let U := partialU (D ε)
      let ω := fun q => Real.log (Ω ε q)
      (|U (U (r ε)) p| ≤ K ∧ |U (U (U (r ε))) p| ≤ K ∧
        |U (U (φ ε)) p| ≤ K ∧ |U (U ω) p| ≤ K) ∧
      (|U (U (U (φ ε))) p| ≤ K ∧ |U (U (U ω)) p| ≤ K) := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hJ
  have hCone : εb < eps1 uIn := by
    have hb := (hJ ⟨hab,le_rfl⟩).2
    unfold bncFamilyCutoff at hb
    exact hb.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have huSmall : -1 < uIn := by linarith [neg_abs_le uIn]
  have hLeft (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huSmall (hea.trans_le hε.1)).mpr (hε.2.trans_lt hCone)).1
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hLeft ε hε).le,uEps_neg (hea.trans_le hε.1)⟩
  have hOrder (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      |uIn| < (curveCoeffEps (b0c n) Λ ε)^(-(1 / ((cEps (b0c n) ε)^2+1))) :=
    ((bncdThm_order_from_reviewed_curve_cutoff hn hΛ).2.2 uIn hCurveCone ε
      ⟨(hJ hε).1,hε.2.trans hCurveRange⟩ (hc ε hε).1).1
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hc hbg.1 hExt hWidth
  have hn1 : 1 ≤ n := by omega
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hea]
  have hGeometry (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε ∧ uEps ε < X ε :=
    ⟨hLeft ε hε,bncdThm_common_cut_after_centre hn1 hea hε.1 (hCut hε).1⟩
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) : IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,hback⟩ := hBn05
    have hrange : ε ∈ Ioo 0 εStar :=
      ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    exact (hback ε hrange).1
  have hAmbient := bncdZ_ambient_of_closed_pieces (X := X) hn hΛ hStar
    (fun _ hε => ⟨(hJ hε).1,hε.2.trans_lt heb⟩) hGeometry hSol hBncdZ
  exact bnc08_steps14_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0 hab hJ
    hbg hExterior hOrder hW hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ)
    hBn05 ⟨hBncdZ.1,hAmbient⟩

end CriticalCollapse.BnChainC
