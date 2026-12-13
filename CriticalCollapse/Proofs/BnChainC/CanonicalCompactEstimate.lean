module

public import CriticalCollapse.Proofs.BnChainC.CanonicalFullEstimate
public import CriticalCollapse.Proofs.BnChainC.ClosedFirstRows
public import CriticalCollapse.Proofs.BnChainC.ReviewedCurveOrder

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2 NCData

/-- Graph node BN-05f. On a nonempty compact
parameter set, the extrema define the enclosing source interval and its
single chart. The full source suppliers are taken on that interval.
The same constant bounds the field and chart norms on the compact set,
including when its extrema coincide. -/
theorem bn05f_on_compact_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ ε₂ εStar : ℝ} {P : ℝ → Prop} {J : Set ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hCompact : IsCompact J) (hNonempty : J.Nonempty)
    (hJ : J ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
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
      J ⊆ Ioc 0 (min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|)))))
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc (sInf J) (sSup J), W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate n (uEps (sInf J)/4)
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
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc (sInf J) (sSup J),
          let S := bncdClosedPiece n Λ uIn (uEps (sInf J)/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc (sInf J) (sSup J), ∀ i : Fin 6,
          let S := bncdClosedPiece n Λ uIn (uEps (sInf J)/4) ε (X ε) i
          ∀ p ∈ S,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    H5 → H6 →
    ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (Ω ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (r ε))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (φ ε))) p|)) ≤ B ∧
      B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (D ε) (r ε) p) ∧
      ∀ ε ∈ J,
        YClass.ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 rbg ε) +
          YClass.ckNorm 4 (bnTildeV n uIn V0 Ω2 rbg ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0)) ≤ B := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ h5 h6
  have hlo : sInf J ∈ J := hCompact.sInf_mem hNonempty
  have hhi : sSup J ∈ J := hCompact.sSup_mem hNonempty
  have hab : sInf J ≤ sSup J := le_csSup hCompact.bddAbove hlo
  have hHull : Icc (sInf J) (sSup J) ⊆
      Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) := fun _ he =>
    ⟨(hJ hlo).1.trans_le he.1,he.2.trans_lt (hJ hhi).2⟩
  have hSub : J ⊆ Icc (sInf J) (sSup J) := fun _ he =>
    ⟨csInf_le hCompact.bddBelow he,le_csSup hCompact.bddAbove he⟩
  have hLeft (ε : ℝ) (he : ε ∈ Icc (sInf J) (sSup J)) : uIn < uEps ε := by
    have hε := hHull he
    have hεCone := hε.2
    unfold bncFamilyCutoff at hεCone
    have hε1 := hεCone.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have huSmall : -1 < uIn := by linarith [neg_abs_le uIn]
    exact ((bn01_between_iff huIn huSmall hε.1).mpr hε1).1
  have hOrder (ε : ℝ) (he : ε ∈ Icc (sInf J) (sSup J)) :
      |uIn| < (curveCoeffEps (b0c n) Λ ε)^(-(1 / ((cEps (b0c n) ε)^2+1))) :=
    ((bncdThm_order_from_reviewed_curve_cutoff hn hΛ).2.2 uIn hCurveCone ε
      ⟨(hCurveRange hlo).1.trans_le he.1,he.2.trans (hCurveRange hhi).2⟩ (hLeft ε he).le).1
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hHull
  have hc (ε : ℝ) (he : ε ∈ Icc (sInf J) (sSup J)) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hLeft ε he).le,uEps_neg (hea.trans_le he.1)⟩
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hc hbg.1 hExt hWidth
  have hn1 : 1 ≤ n := by omega
  have hStar : uEps (sInf J)/4 < 0 := by linarith [uEps_neg hea]
  have hGeometry (ε : ℝ) (he : ε ∈ Icc (sInf J) (sSup J)) : uIn < uEps ε ∧ uEps ε < X ε :=
    ⟨hLeft ε he,bncdThm_common_cut_after_centre hn1 hea he.1 (hCut he).1⟩
  have hSol (ε : ℝ) (he : ε ∈ Icc (sInf J) (sSup J)) : IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,hback⟩ := hBn05
    have hrange : ε ∈ Ioo 0 εStar :=
      ⟨(hHull he).1,(hHull he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    exact (hback ε hrange).1
  have hAmbient := bncdZ_ambient_of_closed_pieces (X := X) hn hΛ hStar
    (fun _ he => ⟨(hHull he).1,he.2.trans_lt heb⟩) hGeometry hSol hBncdZ
  obtain ⟨B,hB,hField,hChart⟩ := bn05f_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0
    hab hHull hbg hExterior hOrder hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 ⟨hBncdZ.1,hAmbient⟩ h5 h6
  exact ⟨B,hB,fun ε he p hp => hField ε (hSub he) p hp,
    fun ε he => hChart ε (hSub he)⟩

end CriticalCollapse.BnChainC
