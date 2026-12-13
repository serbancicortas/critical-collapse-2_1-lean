module

public import CriticalCollapse.Proofs.BnChainC.FullConeLapseJets
public import CriticalCollapse.Proofs.BnChainC.SourceLateWidth
public import CriticalCollapse.Proofs.BnChainC.Step5Polygon

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set B0 B0x287 Elem BnChainA Bnc181 B03265 Gcc258 DoubleNull GGGou2

/-- Graph nodes BNCD-THM and BNC-08#step-5 (BNCD-CLOSE §3.6):
integrate from the literal Def. 6.1 data on the closed late strip in
the fixed common chart. The full BN-05 hypothesis selects the actual
outgoing trace. The compact-J scalar and second-lapse source rows
enter before the transport, which covers the interface and V = 0. -/
theorem bnc08_step5_on_source_late_strip_of_inputs {n : ℕ} (hn : 4 ≤ n)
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
    ∃ A : ℝ, 0 ≤ A ∧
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
    (∀ ε ∈ Icc εa εb, ∀ k : ℕ, k ≤ 3 → ∀ v ∈ Icc (uEps ε) (X ε),
      |((partialV (D ε))^[k] (r ε)) (uEps ε,v)| +
        |((partialV (D ε))^[k] (φ ε)) (uEps ε,v)| +
        |((partialV (D ε))^[k] (fun q => Real.log (Ω ε q))) (uEps ε,v)| ≤ A) ∧
    ∀ (C : ℝ), 0 ≤ C →
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, s ε ≤ p.2 → p.2 ≤ chart 0 → ∀ j ≤ 2,
        |partialU (D ε) (((partialV (D ε))^[j] (φ ε))) p| ≤ C) →
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, s ε ≤ p.2 → p.2 ≤ chart 0 →
        ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (D ε))^[j] (φ ε)) p| ≤ C) →
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, s ε ≤ p.2 → p.2 ≤ chart 0 →
        |partialV (D ε) (partialV (D ε) (Ω ε)) p| ≤ C) →
      ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, s ε ≤ p.2 → p.2 ≤ chart 0 →
      |((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤
        A+(4*C^2+|Λ|/2*C)*(-uIn) := by
  obtain ⟨A,hA,hjet⟩ := bncdTU_full_common_cone_jets
    hn hΛ huIn hu1 hV0 hab hJ hbg hExterior
  refine ⟨A,hA,?_⟩
  intro κ₁ Vcut Ω r φ Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd
    hBn05 hVcut s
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
  have hzeroWidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : s ε < chart 0 := by
    have he := (hJ hε).1
    have hq := b0Par_c_pos n hn
    have hcoef : NCData.cEps (b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hε.2.trans_lt heb).ne') hq.ne'
    have heq : vCurve ((1-ε)*b0c n) Λ (uEps ε) =
        NCData.vCurveEps (b0c n) Λ ε (uEps ε) := by
      simp [vCurve,NCData.vCurveEps,NCData.cEps,NCData.zEps,NCData.alphaEps,zC,alphaC,neg_mul]
    have hneg : coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε)) < 0 := by
      rw [heq]
      exact SmallB151.coordV_neg (NCData.vCurveEps_neg _ _ _ _ hΛ hcoef (uEps_neg he))
    exact (bnc01_common_smooth hn1 hStar).2.1 hneg
  have hCap (ε : ℝ) (hε : ε ∈ Icc εa εb) : chart 0 ≤ X ε :=
    (bnc01_common_smooth hn1 hStar).2.1.monotone (hVcut ε hε).1
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : s ε < X ε :=
    (hzeroWidth ε hε).trans_le (hCap ε hε)
  have hStarRange (ε : ℝ) (hε : ε ∈ Icc εa εb) : ε ∈ Ioo 0 εStar :=
    ⟨(hJ hε).1,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨c₀,hc₀,hB⟩ := hBn05
  have hs (ε : ℝ) (hε : ε ∈ Icc εa εb) := (hB ε (hStarRange ε hε)).1
  have hpos (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ)
      (hp : p ∈ D ε) (hpt : p.1 < p.2) : 0 < r ε p :=
    (hB ε (hStarRange ε hε)).2.2.2.2.2.1 p hp (fun h => hpt.ne h)
  have hOutgoing (ε : ℝ) (hε : ε ∈ Icc εa εb)
      (k : ℕ) (hk : k ≤ 3) (v : ℝ) (hv : v ∈ Icc (uEps ε) (X ε)) :
      |((partialV (D ε))^[k] (r ε)) (uEps ε,v)| +
        |((partialV (D ε))^[k] (φ ε)) (uEps ε,v)| +
        |((partialV (D ε))^[k] (fun q => Real.log (Ω ε q))) (uEps ε,v)| ≤ A := by
    let I := Icc (uEps ε) (X ε)
    have hI := uniqueDiffOn_Icc ((hLow ε hε).trans (hwidth ε hε))
    have hline : MapsTo (fun x : ℝ => (uEps ε,x)) I (D ε) :=
      fun x hx => ⟨(hleft ε hε).le,le_rfl,hx.1,hx.2⟩
    have hlog := (hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne')
    have data (x : ℝ) (hx : x ∈ I) := (hB ε (hStarRange ε hε)).2.2.1
      (uEps ε,x) ⟨rfl,hx⟩
    have identify {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
        (hF : ContDiffOn ℝ 3 F (D ε)) (he : EqOn (fun x => F (uEps ε,x)) f I) :
        ((partialV (D ε))^[k] F) (uEps ε,v) = iteratedDerivWithin k f I v := by
      rw [← Prio9.bn06_null_line_jets (hs ε hε).2.1 hI _ hline k
        (hF.of_le (by exact_mod_cast hk)) v hv, iteratedDerivWithin_congr he hv]
    rw [identify ((hs ε hε).2.2.2.1.of_le (by norm_num)) (fun x hx => (data x hx).2.1),
      identify (hs ε hε).2.2.2.2.1 (fun x hx => (data x hx).2.2),
      identify hlog (fun x hx => congrArg Real.log (data x hx).1)]
    exact (hjet ε hε (Vcut ε) (hVcut ε hε)).2.2.2 k hk v hv
  refine ⟨hOutgoing,?_⟩
  intro C hC hMixed hV hΩ
  have hData (ε : ℝ) (hε : ε ∈ Icc εa εb) (v : ℝ) (hv : v ∈ Icc (s ε) (X ε)) :
      |((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) (uEps ε,v)| ≤ A :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (hOutgoing ε hε 3 le_rfl v ⟨(hLow ε hε).le.trans hv.1,hv.2⟩)
  let T := fun ε => bnc04Domain uIn (uEps ε) (chart 0)
  have hTD (ε : ℝ) (hε : ε ∈ Icc εa εb) : T ε ⊆ D ε :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hCap ε hε)⟩
  have hT (ε : ℝ) (hε : ε ∈ Icc εa εb) : UniqueDiffOn ℝ (T ε) :=
    LocRi191.gtContU_uniqueDiff_kM (hleft ε hε) ((hLow ε hε).trans (hzeroWidth ε hε))
  have hSolT (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    Model2.isDoubleNullSolution_mono (hs ε hε) (hTD ε hε) (hT ε hε)
  have transfer (ε : ℝ) (hε : ε ∈ Icc εa εb) {f : ℝ × ℝ → ℝ}
      (w : List Bool) (hf : ContDiffOn ℝ w.length f (D ε)) (p : ℝ × ℝ) (hp : p ∈ T ε) :
      wordPartial (T ε) w f p = wordPartial (D ε) w f p :=
    GtCore148.gt22_words_subset (hTD ε hε) (hT ε hε) (hs ε hε).2.1 w hf hp
  have hLog (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (D ε) :=
    (hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne')
  have hLogEq (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ T ε) :
      ((partialV (T ε))^[3] (fun q => Real.log (Ω ε q))) p =
      ((partialV (D ε))^[3] (fun q => Real.log (Ω ε q))) p :=
    transfer ε hε [false,false,false] (hLog ε hε) p hp
  have hbound := bnc08_step5_on_polygon hC hleft hLow hzeroWidth
    (L := -uIn) (A := A) (fun ε hε => by linarith [uEps_neg ((hJ hε).1)])
    hSolT (fun ε hε p hp => hpos ε hε p (hTD ε hε hp)) ?_ ?_ ?_ ?_
  · intro ε hε p hp hpS hpZero
    have hpT : p ∈ T ε := ⟨hp.1,hp.2.1,hp.2.2.1,hpZero⟩
    rw [← hLogEq ε hε p hpT]
    exact hbound ε hε p hpT hpS
  · intro ε hε p hp hpS k hk
    have hlen : (List.replicate k false).length.succ ≤ 3 := by simpa using Nat.succ_le_succ hk
    have he := transfer ε hε (true :: List.replicate k false)
      ((hs ε hε).2.2.2.2.1.of_le (by exact_mod_cast hlen)) p hp
    simp only [wordPartial,bnc08_vword] at he
    rw [he]
    exact hMixed ε hε p (hTD ε hε hp) hpS hp.2.2.2 k hk
  · intro ε hε p hp hpS k hk1 hk3
    have hlen : (List.replicate k false).length ≤ 3 := by simpa using hk3
    have he := transfer ε hε (List.replicate k false)
      ((hs ε hε).2.2.2.2.1.of_le (by exact_mod_cast hlen)) p hp
    simp only [bnc08_vword] at he
    rw [he]
    exact hV ε hε p (hTD ε hε hp) hpS hp.2.2.2 k hk1 hk3
  · intro ε hε p hp hpS
    have he := transfer ε hε [false,false] ((hs ε hε).2.2.1.of_le (by norm_num)) p hp
    change partialV (T ε) (partialV (T ε) (Ω ε)) p =
      partialV (D ε) (partialV (D ε) (Ω ε)) p at he
    rw [he]
    exact hΩ ε hε p (hTD ε hε hp) hpS hp.2.2.2
  · intro ε hε v hv
    rw [hLogEq ε hε (uEps ε,v) ⟨(hleft ε hε).le,le_rfl,(hLow ε hε).le.trans hv.1,hv.2⟩]
    exact hData ε hε v ⟨hv.1,hv.2.trans (hCap ε hε)⟩

end CriticalCollapse.BnChainC
