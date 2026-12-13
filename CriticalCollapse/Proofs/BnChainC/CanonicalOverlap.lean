module

public import CriticalCollapse.Proofs.BnChainC.CanonicalEarlyFirstRows
public import CriticalCollapse.Proofs.BnChainC.EarlyStripTransport
public import CriticalCollapse.Proofs.BnChainC.EarlyStripInitialJets
public import CriticalCollapse.Proofs.BnChainC.ExplicitAmbientCorner
public import CriticalCollapse.Proofs.BnChainC.SourceLateStripLapse

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 B03265 Gcc258 DoubleNull Geom GGGou2 NCData

/-- Graph nodes BNCD-THM and BNC09-THM (BNCD-CLOSE §§3.5–3.8). At one common width, the early ingoing transport
starts at half the width while the near-centre scalar and log-lapse
estimates extend to the full width. This records the overlap needed for
the pure outgoing transports of BNC-08 on the same retained polygon. -/
theorem bncdThm_early_and_near_rows_at_actual_cutoff_of_inputs {n : ℕ} (hn : 4 ≤ n)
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
        (-(1 / ((NCData.cEps (b0c n) ε) ^ 2 + 1))))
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
        (H5 → H6 → ∃ M > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
            |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)),
    ∃ δ > 0,
      (∀ ε ∈ Icc εa εb, uIn < uEps ε ∧ uEps ε+δ ≤ X ε) ∧
      (∃ A ≥ 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, p.2-p.1 ≤ δ →
        |wordPartial (D ε) [true,true] (φ ε) p| ≤ A ∧
        (∀ w : List Bool, w.length=3 →
          |wordPartial (D ε) w (φ ε) p| ≤ A ∧
          |wordPartial (D ε) w (fun q => Real.log (Ω ε q)) p| ≤ A)) ∧
      (∃ K > 0, ∀ ε ∈ Icc εa εb,
        ∀ p ∈ kM uIn (uEps ε) (chart (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))),
        δ/2 ≤ p.2-p.1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (D ε))^[j] (r ε)) p| +
          |((partialV (D ε))^[j] (φ ε)) p| +
          |((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) p| ≤ K) ∧
        |((partialV (D ε))^[j] (Ω ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (D ε) ((partialV (D ε))^[j] (r ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (φ ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (Ω ε)) p| ≤ K)) := by
  intro κ₁ Ω r φ Vcut Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 H5 H6 hBncdZ
  have hRad := bncdThm_radius_at_actual_cutoff_of_bn05 hn hΛ huIn hu1 hV0 hab hJ hbg
    hExterior hW.le hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05
  obtain ⟨hea,heb⟩ := bnc0901S_compact_upper hab hJ
  have hSmall : -1 < uIn := by linarith [neg_abs_le uIn]
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hea]
  have hChart : uEps εa ≤ uEps εa/4 := by linarith [uEps_neg hea]
  have hCone : εb < eps1 uIn := by
    have hb := (hJ ⟨hab,le_rfl⟩).2
    unfold bncFamilyCutoff at hb
    exact hb.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hLeft (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn hSmall (hea.trans_le hε.1)).mpr (hε.2.trans_lt hCone)).1
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hLeft ε hε).le,uEps_neg (hea.trans_le hε.1)⟩
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
    fun p hp => (hExterior p hp).2.trans_le (hExterior p hp).1
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le hc hbg.1 hExt hWidth
  obtain ⟨δ,hδ,hGap⟩ :=
    bncdThm_actual_late_width hn hΛ huIn hStar hea heb hCone hSmall hChart hOrder
  have hn1 : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn1 hStar).2.1
  let s := fun ε => chart (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))

  obtain ⟨A,hA,hConeJets⟩ := bnc08_step5_on_source_late_strip_of_inputs
    hn hΛ huIn hu1 hV0 hab hJ hbg hExterior hOrder
  have hJets := (hConeJets (κ₁ := κ₁) (Vcut := Vcut) (Ω := Ω) (r := r) (φ := φ)
    hBn05 (fun ε hε => hCut hε)).1
  have hFirstPackage := bncdThm_first_rows_at_actual_cutoff_of_inputs hn hΛ huIn hu1 hV0
    hab hJ hbg hExterior hOrder hW hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) hBn05 hBncdZ
  obtain ⟨B,hB,hFirst⟩ := hFirstPackage.1
  obtain ⟨Q,hQ,η,hη,hη0,hCorner⟩ :=
    bnc09_from_ambient_bn05_on_explicit_cone n hn Λ hΛ huIn hu1 hV0 hbg hab hJ
  let w := min (bncLeftWidth (b0c n) Λ uIn εa εb) η
  have heaJ : εa ∈ Icc εa εb := ⟨le_rfl,hab⟩
  have hNear (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    ((hCorner ε hε).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2
      (κ₁ := κ₁) (Vcut := Vcut) (Ω := Ω) (r := r) (φ := φ) hBn05 (hCut hε).1).2
  have hw : 0 < w := (hNear εa heaJ).1
  let width := min w δ
  have hwidth : 0 < width := lt_min hw hδ
  let T := fun ε => kM uIn (uEps ε) (s ε)
  have hWidths (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      uIn < uEps ε ∧ uEps ε+width ≤ s ε ∧ s ε ≤ X ε := by
    have hsEq : vCurveEps (b0c n) Λ ε (uEps ε) =
        vCurve ((1-ε)*b0c n) Λ (uEps ε) := by
      simp [vCurve,vCurveEps,cEps,zEps,alphaEps,zC,alphaC,neg_mul]
    have hδs : δ < s ε-uEps ε :=
      hGap ε hε (uEps ε,s ε) le_rfl (by simp only [s,hsEq]; exact le_rfl)
    have hcoef : cEps (b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hε.2.trans_lt heb).ne') (b0Par_c_pos n hn).ne'
    have hNeg := SmallB151.coordV_neg (n := n) (vCurveEps_neg _ _ _ _ hΛ hcoef (hc ε hε).2)
    exact ⟨hLeft ε hε,by linarith [min_le_right w δ],
      hMono.monotone (hNeg.le.trans (hCut hε).1)⟩
  have hTD (ε : ℝ) (hε : ε ∈ Icc εa εb) : T ε ⊆ D ε := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hWidths ε hε).2.2⟩
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) : IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    have hRange : ε ∈ Ioo 0 εStar :=
      ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    exact (hBn05.choose_spec.2 ε hRange).1
  let M := 1+B
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hEarly (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ T ε) :
      |r ε p| ≤ M ∧ |Ω ε p| ≤ M ∧
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q))],
        |partialU (D ε) f p| + |partialV (D ε) f p| ≤ M := by
    obtain ⟨_,hΩ,hr,hr',_,hf⟩ := hFirst ε hε p hp
    have hBM : B ≤ M := by dsimp [M]; linarith
    rw [abs_of_nonneg hr,abs_of_pos ((hSol ε hε).2.2.2.2.2.1 p (hTD ε hε hp))]
    exact ⟨hr'.trans hBM,hΩ.trans hBM,fun f hmem => (hf f (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem ⊢
      tauto)).trans hBM⟩
  let N := 8 * max (bncKL3 (bncFamilyRadius (b0c n) Λ εa)
      (bncA2 (b0c n) εa) (bncA3 (b0c n) εa)) (4*(1+bncA2 (b0c n) εa)) + (w+2)*Q
  have hThird (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ T ε)
      (hpw : p.2-p.1 ≤ width) :
      |((partialV (D ε))^[3] (φ ε)) p| +
        |((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ max 0 N := by
    have h := (hNear ε hε).2.2 p ⟨hTD ε hε hp,hpw.trans (min_le_left _ _)⟩
    have h' := ((h.2.1 [false,false,false] rfl).trans (le_max_right 0 N))
    simpa only [wordPartial,Function.iterate_succ_apply',Function.iterate_zero_apply] using h'
  obtain ⟨I,hI,hInitial⟩ := bncdThm_early_initial_jets_from_near_centre hwidth
    (zero_le_one.trans hM) (le_max_left 0 N) hWidths hSol hEarly hThird
  obtain ⟨m,hm,hR⟩ := hRad
  obtain ⟨K,hK,hk⟩ := bncdThm_transport_from_near_centre_and_cone
    (δ := width/2) (A := max A I) (L := -uIn) hm (by linarith) hM
    (hA.trans (le_max_left _ _))
    (fun ε hε => ⟨hLeft ε hε,by linarith [(hWidths ε hε).2.1],(hWidths ε hε).2.2,
      by linarith [uEps_neg ((hJ hε).1)]⟩)
    hSol (fun ε hε p hp => (hR ε hε p (hTD ε hε hp)).2.1) hEarly
    (fun ε hε p hp htop j hj hj' => by
      rcases htop with htop | htop
      · rcases p with ⟨u,v⟩
        change u = uEps ε at htop
        subst u
        exact (hJets ε hε j hj' v ⟨hp.2.2.1,(hTD ε hε hp).2.2.2⟩).trans (le_max_left _ _)
      · exact (hInitial ε hε p hp htop j hj hj').trans (le_max_right _ _))
  refine ⟨width,hwidth,?_,⟨max 0 N,le_max_left _ _,?_⟩,K,hK,hk⟩
  · intro ε hε
    obtain ⟨hleft,hgap,hend⟩ := hWidths ε hε
    exact ⟨hleft,hgap.trans hend⟩
  · intro ε hε p hp hgap
    obtain ⟨hSecond,hThird,_⟩ := (hNear ε hε).2.2 p
      ⟨hp,hgap.trans (min_le_left _ _)⟩
    have hU : |wordPartial (D ε) [true,true] (φ ε) p| ≤ N := by
      change |partialU (D ε) (partialU (D ε) (φ ε)) p| ≤ N
      change |partialU (D ε) (partialU (D ε) (φ ε)) p| +
        |partialU (D ε) (partialU (D ε) (partialV (D ε) (φ ε))) p| +
        |partialU (D ε) (partialU (D ε) (partialU (D ε) (φ ε))) p| ≤ N at hSecond
      linarith [abs_nonneg (partialU (D ε) (partialU (D ε) (partialV (D ε) (φ ε))) p),
        abs_nonneg (partialU (D ε) (partialU (D ε) (partialU (D ε) (φ ε))) p)]
    exact ⟨hU.trans (le_max_right _ _),fun w hw => by
      have h : |wordPartial (D ε) w (φ ε) p| +
          |wordPartial (D ε) w (fun q => Real.log (Ω ε q)) p| ≤ N := hThird w hw
      exact ⟨(le_of_add_le_of_nonneg_left h
          (abs_nonneg (wordPartial (D ε) w (fun q => Real.log (Ω ε q)) p))).trans
          (le_max_right 0 N),
        (le_of_add_le_of_nonneg_right h (abs_nonneg (wordPartial (D ε) w (φ ε) p))).trans
          (le_max_right 0 N)⟩⟩

end CriticalCollapse.BnChainC
