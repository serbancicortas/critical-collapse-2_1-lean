module

public import CriticalCollapse.Proofs.BnChainC.SourceLateStripLapse
public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces
public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull GGGou2

/-- Graph nodes BNCD-THM and BNC-08#step-5 (BNCD-CLOSE §3.6 and §3.8;
BN-CONTINUITY L.189–191). The outgoing Def. 6.1 jets and the centre
normalization supply the initial values and the first `u`
derivatives for transport on the closed second-strip and exterior
rectangle. The global BNCD-Z clause is used with its H5/H6 qualification.
The bound includes the interface, V = 0, and the retained outer edge. -/
theorem bncdThm_late_rows_from_source_of_inputs {n : ℕ} (hn : 4 ≤ n)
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
    (hOrder : ∀ ε ∈ Icc εa εb, |uIn| <
      (NCData.curveCoeffEps (b0c n) Λ ε) ^
        (-(1 / ((NCData.cEps (b0c n) ε) ^ 2 + 1)))) :
    ∀ {κ₁ : ℝ} {Vcut : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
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
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))

    (_hVcut : ∀ ε ∈ Icc εa εb, Vcut ε ∈ Icc 0 V0),
    let s := fun ε => chart
      (coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε)))
    ∀ {H5 H6 : Prop}
      (_hBncdR : ∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p)
      (_hBncdZ :
        (∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ Icc εa εb,
          let S := bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
          ∀ p ∈ S, M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV S (r ε) p| + |partialV S (φ ε) p| +
            |partialV S (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
            |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    H5 → H6 → ∃ K > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, s ε ≤ p.2 →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (D ε))^[j] (r ε)) p| +
          |((partialV (D ε))^[j] (φ ε)) p| +
          |((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) p| ≤ K) ∧
        |((partialV (D ε))^[j] (Ω ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (D ε) ((partialV (D ε))^[j] (r ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (φ ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (Ω ε)) p| ≤ K) := by
  intro κ₁ Vcut Ω r φ Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 hVcut s H5 H6 hBncdR hBncdZ h5 h6
  obtain ⟨A,hA,hConeJets⟩ := bnc08_step5_on_source_late_strip_of_inputs
    hn hΛ huIn hu1 hV0 hab hJ hbg hExterior hOrder
  have hJets := (hConeJets (κ₁ := κ₁) (Vcut := Vcut) (Ω := Ω) (r := r) (φ := φ)
    hBn05 hVcut).1
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hJ
  let vStar := uEps εa/4
  have hStar : vStar < 0 := by dsimp [vStar]; linarith [uEps_neg hea]
  have hChart : uEps εa ≤ vStar := by dsimp [vStar]; linarith [uEps_neg hea]
  have hCone : εb < eps1 uIn := by
    have hb := (hJ ⟨hab,le_rfl⟩).2
    unfold bncFamilyCutoff at hb
    exact hb.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have huSmall : -1 < uIn := by linarith [neg_abs_le uIn]
  obtain ⟨δ,hδ,hGap⟩ :=
    bncdThm_actual_late_width (n := n) hn hΛ huIn hStar hea heb hCone huSmall hChart hOrder
  have hleft (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huSmall (hea.trans_le hε.1)).mpr (hε.2.trans_lt hCone)).1
  have hLow (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε < s ε := by
    linarith [hGap ε hε (uEps ε,s ε) le_rfl le_rfl]
  have hn1 : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn1 hStar).2.1
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : s ε < X ε := by
    have hq := b0Par_c_pos n hn
    have hcoef : NCData.cEps (b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hε.2.trans_lt heb).ne') hq.ne'
    have heq : vCurve ((1-ε)*b0c n) Λ (uEps ε) =
        NCData.vCurveEps (b0c n) Λ ε (uEps ε) := by
      simp [vCurve,NCData.vCurveEps,NCData.cEps,NCData.zEps,NCData.alphaEps,zC,alphaC,neg_mul]
    have hneg : coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε)) < 0 := by
      rw [heq]
      exact SmallB151.coordV_neg (NCData.vCurveEps_neg _ _ _ _ hΛ hcoef (uEps_neg ((hJ hε).1)))
    exact hMono (hneg.trans_le (hVcut ε hε).1)
  have hright (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε < X ε :=
    (hLow ε hε).trans (hwidth ε hε)
  have hStarRange (ε : ℝ) (hε : ε ∈ Icc εa εb) : ε ∈ Ioo 0 εStar :=
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  obtain ⟨m,hm,hR⟩ := hBncdR
  obtain ⟨M,hM,hZ⟩ := hBncdZ.2 h5 h6
  let L := max 0 (chart V0-uIn)
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨U,hU,firstU⟩ := bncdU1_of_bounds Λ m M L hm hM hL
  have hFirstU (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |partialU (D ε) (r ε) p| + |partialU (D ε) (φ ε) p| +
        |partialU (D ε) (fun q => Real.log (Ω ε q)) p| ≤ U := by
    have hsol := (hB ε (hStarRange ε hε)).1
    have hcen := (hB ε (hStarRange ε hε)).2.2.2.1
    have hgeo := bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)
    have hrc := bncdU1_polygon_centre (hleft ε hε) (hright ε hε) hsol
      (fun t ht => (hcen (t,t) ⟨ht,rfl⟩).1)
      (fun t ht => (hcen (t,t) ⟨ht,rfl⟩).2.2.2.1)
      (fun q hq => (hZ ε hε q hq).2.2.1)
    refine firstU (X ε) (D ε) (Ω ε) (r ε) (φ ε) hsol hgeo.1 hrc
      (fun t ht => (hcen (t,t) ⟨ht,rfl⟩).2.1) ?_ (hR ε hε) (hZ ε hε) p hp
    intro q hq
    obtain ⟨hlt,hv,hLen,hRay⟩ := hgeo.2.2 q hq
    exact ⟨hlt,hv,hLen.trans ((sub_le_sub_right (hMono.monotone (hVcut ε hε).2) uIn).trans
      (le_max_right _ _)),hRay⟩
  let B := M+U+1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨K,hK,hbound⟩ := bncdALG_ambient_rectangle Λ (m*δ) B A (-uIn)
    (mul_pos hm hδ) hB1 hA
  refine ⟨K,hK,?_⟩
  intro ε hε p hp hpS
  have hsub : Icc uIn (uEps ε) ×ˢ Icc (s ε) (X ε) ⊆ D ε := by
    intro q hq
    exact ⟨hq.1.1,hq.1.2,hq.1.2.trans ((hLow ε hε).le.trans hq.2.1),hq.2.2⟩
  have hsol := (hB ε (hStarRange ε hε)).1
  refine hbound uIn (uEps ε) (s ε) (X ε) (D ε) (Ω ε) (r ε) (φ ε)
    (hleft ε hε) (hwidth ε hε) (by linarith [uEps_neg ((hJ hε).1)]) hsol hsub
    ?_ ?_ ?_ ?_ p ⟨⟨hp.1,hp.2.1⟩,hpS,hp.2.2.2⟩
  · intro q hq
    exact (hR ε hε q (hsub hq)).2.2 δ hδ (hGap ε hε q hq.1.2 hq.2.1).le
  · intro q hq
    have hz := hZ ε hε q (hsub hq)
    have hu := hFirstU ε hε q (hsub hq)
    have ho := hsol.2.2.2.2.2.1 q (hsub hq)
    rw [abs_of_nonneg hz.2.2.1,abs_of_pos ho]
    dsimp [B]
    refine ⟨by linarith [hz.2.2.2.1],by linarith [hz.2.1],?_,?_,?_,?_,?_⟩
    all_goals linarith [hz.2.2.2.2,
      abs_nonneg (partialU (D ε) (r ε) q),
      abs_nonneg (partialU (D ε) (φ ε) q),
      abs_nonneg (partialU (D ε) (fun t => Real.log (Ω ε t)) q),
      abs_nonneg (partialV (D ε) (r ε) q),
      abs_nonneg (partialV (D ε) (φ ε) q),
      abs_nonneg (partialV (D ε) (fun t => Real.log (Ω ε t)) q),
      abs_nonneg (φ ε q)]
  · intro q hq
    have hu := hFirstU ε hε q (hsub hq)
    dsimp [B]
    linarith [abs_nonneg (partialU (D ε) (r ε) q),abs_nonneg (partialU (D ε) (φ ε) q)]
  · intro ξ hξ k _ hk
    exact hJets ε hε k hk ξ ⟨(hLow ε hε).le.trans hξ.1,hξ.2⟩

end CriticalCollapse.BnChainC
