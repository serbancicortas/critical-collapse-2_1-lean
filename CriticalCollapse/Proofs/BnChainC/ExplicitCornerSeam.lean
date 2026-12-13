module

public import CriticalCollapse.Proofs.BnChainC.CompactCornerCone
public import CriticalCollapse.Proofs.BnChainC.ExplicitConeData
public import CriticalCollapse.Proofs.BnChainC.OneSidedCornerSeam
public import CriticalCollapse.Proofs.BnChainA.CommonConeVertex

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem B03265 Loc4 Bnc04b SmallSet2.Unique BnChainA

/-- Graph nodes BNC09-Rp-ID, BNC09-THM and BNC09-10: corner identification and seam regularity with the Def. 6.1
lapse written explicitly in the original incoming coordinate. The corner
compares to the normalized exponential formula on the negative part of the
cone. -/
theorem bnc0910_on_explicit_source_cone_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
    {uIn V0 : ℝ} (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, rbg (u,b0VGamma N u)=0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 rbg (u,b0VGamma N u)=0 ∧
        φbg (u,b0VGamma N u)=-b0c N*Real.log (-u) ∧
        partialV (b0P N uIn V0) rbg (u,b0VGamma N u)/
          (2*(N:ℝ)*|b0VGamma N u|^(2*(N:ℝ)-1))=1/2) :
    ∀ {εa εb ε₂ εStar : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
      δ ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧
    let slope := partialV (b0D uIn) (fun p => rbg (toUV N p))
    let rC := fun ε y => rbg (toUV N (uEps ε,uEps ε+y))
    let φC := fun ε y => (1-ε)*φbg (toUV N (uEps ε,uEps ε+y))
    let ωC := fun ε y =>
      (1-ε)^2 * Real.log (paperLapse N Ω2 (uEps ε,uEps ε+y) / slope (uEps ε,uEps ε+y)) +
        Real.log (slope (uEps ε,uEps ε+y)) + ε*(2-ε)*Real.log 2
    ∀ ε ∈ Icc εa εb,
    let c := Elem.uEps ε
    let X := bncCornerSigma (b0c N) Λ uIn εa εb ε
    let rS := toNullField X.1
    let ωS := toNullField X.2.1
    let φS := toNullField X.2.2
    ∃ R W F : ℝ × ℝ → ℝ,
    let K := bnc04Domain (c-δ) c (c+δ)
    IsDoubleNullSolution 3 Λ K (fun p => Real.exp (W p)) R F ∧
    ContDiffOn ℝ 3 W K ∧
    Inv.fieldCkNorm 3 (bncQuadrant c δ) F+Inv.fieldCkNorm 3 (bncQuadrant c δ) W+
      Inv.fieldCkNorm 4 (bncQuadrant c δ) R ≤ C ∧
    (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
      ∀ p ∈ bncQuadrant c δ, |wordPartial K wp F p|+|wordPartial K ww W p|+
        |wordPartial K wr R p| ≤ C) ∧
    EqOn R rS (centreTriangle (c-δ) c) ∧ EqOn W ωS (centreTriangle (c-δ) c) ∧
    EqOn F φS (centreTriangle (c-δ) c) ∧
    (∀ v ∈ Icc c (c+δ), R (c,v)=rC ε (v-c) ∧ W (c,v)=ωC ε (v-c) ∧ F (c,v)=φC ε (v-c)) ∧
    (∀ t ∈ Icc (c-δ) c, R (t,t)=0 ∧ partialV K R (t,t)=1/2 ∧
      W (t,t)=0 ∧ F (t,t)=bncCentreDatum (b0c N) ε t) ∧
    (∀ p ∈ K, p.1 < p.2 → 0 < R p) ∧
    (∀ r' ω' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle (c-δ) c) (fun p => Real.exp (ω' p)) r' φ' →
      (∀ p ∈ centreTriangle (c-δ) c, p.1 < p.2 → 0 < r' p) →
      (∀ t ∈ Icc (c-δ) c, r' (t,t)=0 ∧ partialV (centreTriangle (c-δ) c) r' (t,t)=1/2 ∧
        ω' (t,t)=0 ∧ φ' (t,t)=bncCentreDatum (b0c N) ε t) →
      bnc09QuadrantClass Λ c δ r' ω' φ' →
      (∀ v ∈ Icc c (c+δ), r' (c,v)=rC ε (v-c) ∧ ω' (c,v)=ωC ε (v-c) ∧ φ' (c,v)=φC ε (v-c)) →
      ∀ p ∈ K, r' p=R p ∧ ω' p=W p ∧ φ' p=F p) ∧
    ∀ {κ₁ : ℝ} {Vcut : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
    let _O := fun e v => Real.exp (ωC e (v-uEps e))
    let Oold := fun e => bnc09PhysicalConeLapse N uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate N (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma N (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma N (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (centreTriangle uIn (Elem.uEps ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Icc uIn (Elem.uEps ε) ×ˢ Icc (Elem.uEps ε) (X ε))
        (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (centreTriangle uIn (Elem.uEps ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (centreTriangle uIn (Elem.uEps ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c N)*Real.log (-p.1))) ∧
      (∀ p ∈ centreTriangle uIn (Elem.uEps ε),
        0 < partialV (centreTriangle uIn (Elem.uEps ε)) (r ε) p) ∧
      (∀ p ∈ Icc uIn (Elem.uEps ε) ×ˢ Icc (Elem.uEps ε) (X ε),
        0 < partialV (Icc uIn (Elem.uEps ε) ×ˢ Icc (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε ∩ centreTriangle uIn (Elem.uEps ε),
        c₀ ≤ partialV (centreTriangle uIn (Elem.uEps ε)) (r ε) p) ∧
      (∀ p ∈ initialXi ε ∩ (Icc uIn (Elem.uEps ε) ×ˢ Icc (Elem.uEps ε) (X ε)),
        c₀ ≤ partialV (Icc uIn (Elem.uEps ε) ×ˢ Icc (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (_hVcut : 0 ≤ Vcut ε),
    (EqOn (r ε) R K ∧ EqOn (fun p => Real.log (Ω ε p)) W K ∧ EqOn (φ ε) F K) ∧
    (let δJ := min (bncLeftWidth (Elem.b0c N) Λ uIn εa εb) δ
     let KL := max (bncKL3 (bncFamilyRadius (Elem.b0c N) Λ εa)
       (bncA2 (Elem.b0c N) εa) (bncA3 (Elem.b0c N) εa)) (4*(1+bncA2 (Elem.b0c N) εa))
     let CQ := (δJ+2)*C
     let D := bnc04Domain uIn c (X ε)
     0 < δJ ∧ C ≤ CQ ∧ ∀ p ∈ nearCentre uIn c (X ε) δJ,
       (|partialU D (partialU D (φ ε)) p|+
        |partialU D (partialU D (partialV D (φ ε))) p|+
        |partialU D (partialU D (partialU D (φ ε))) p| ≤ 8*KL+CQ) ∧
       (∀ w : List Bool, w.length=3 →
         |wordPartial D w (φ ε) p|+|wordPartial D w (fun z => Real.log (Ω ε z)) p| ≤ 8*KL+CQ) ∧
       (∀ w : List Bool, w.length=4 → |wordPartial D w (r ε) p| ≤ 8*KL+CQ)) ∧
    ContDiffOn ℝ 3 (φ ε) (bnc04Domain uIn c (X ε)) ∧
    ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (bnc04Domain uIn c (X ε)) ∧
    ContDiffOn ℝ 4 (r ε) (bnc04Domain uIn c (X ε)) ∧
    ContDiffOn ℝ 3 (Ω ε) (bnc04Domain uIn c (X ε)) := by
  intro εa εb ε₂ εStar P hab hJ
  obtain ⟨KC,hKC,hcone⟩ := bnc09_compact_source_cone_norm hn hΛ hab hJ huIn hu1 hV0 hbg
  obtain ⟨C,hC,H,hH,hHη,_,δ,hδ,hδH,assemble⟩ :=
    bnc0910_from_landed_corner_of_one_sided_bn05 N hn Λ hΛ huIn hu1 hV0 hbg hab hJ hKC
  refine ⟨C,hC,δ,hδ,hδH.trans hHη,?_⟩
  intro slope rC φC ωC
  have data := hcone H hH hHη
  have chart := bnc09_prescribed_corner_chart (q := b0c N) (show 1 ≤ N by omega)
    hΛ hab huIn hu1 hJ
  intro ε hε
  obtain ⟨R,W,F,hsol,hw,hnorm,htop,hrS,hwS,hfS,htrace,hcentre,hpos,hunique,transfer⟩ :=
    assemble rC ωC φC
    (fun ε hε => (data ε hε).1)
    (fun ε hε => (data ε hε).2.2.1)
    (fun ε hε => (data ε hε).2.1)
    (fun ε hε => (data ε hε).2.2.2.1)
    (fun ε hε => (data ε hε).2.2.2.2.1)
    (fun ε hε => (data ε hε).2.2.2.2.2.2)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun ε hε => (data ε hε).2.2.2.2.2.1) ε hε
  refine ⟨R,W,F,hsol,hw,hnorm,htop,hrS,hwS,hfS,htrace,hcentre,hpos,hunique,?_⟩
  intro κ₁ Vcut Ω r φ O Oold common X Jv toXi Dfamily Dv Ωv rv φv initialXi initialV
    inv Ωd rd φd hBn05 hVcut
  have hretains : uEps ε+δ ≤ X ε :=
    ((chart.2.2 ε hε δ (hδH.trans hHη) (Vcut ε) hVcut).1).le
  obtain ⟨hη,hleft,hright,_⟩ :=
    bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn hu1 hε
  have he := (hJ hε).1
  have hea := (hJ ⟨le_rfl,hab⟩).1
  have ha := bn01_strictAntiOn.antitoneOn hea he hε.1
  have hc : uEps ε ∈ Ico uIn 0 := ⟨by linarith,uEps_neg he⟩
  have htop : uEps ε+δ < uEps εa/4 := by
    linarith [hδH.trans hHη,uEps_neg hea]
  apply transfer hBn05 hretains
  intro v hv
  have hleftChart : uEps ε < uEps εa/4 := by linarith
  have trace := bndO1_common_cone_negative_trace hn hleftChart chart.2.1 hVcut
    (r := fun V => rbg (uEps ε,V)) (Ω := Oold ε) (φ := fun V => (1-ε)*φbg (uEps ε,V))
    (R := fun v => rbg (toUV N (uEps ε,v))) (O := O ε)
    (P := fun v => (1-ε)*φbg (toUV N (uEps ε,v)))
    (fun v hv => by
      have hv0 : v < 0 := hv.2.trans_lt chart.2.1
      refine ⟨rfl, ?_, rfl⟩
      dsimp only [Oold,bnc09PhysicalConeLapse]
      rw [ite_eq_left (b0Vchart_neg hv0),bnc01_power_inverse (by omega) hv0]
      dsimp only [O,ωC]
      rw [show uEps ε+(v-uEps ε)=v by ring])
  obtain ⟨hrd,hlog,hφd⟩ := trace v ⟨hv.1,hv.2.trans htop.le⟩
  have heStar : ε ∈ Ioo (0:ℝ) εStar :=
    ⟨he,(hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨_,_,hB⟩ := hBn05
  obtain ⟨_,hQ,_,hData,_,_,_,_,_,_,_⟩ := hB ε heStar
  have hΩd : 0 < Ωd ε (uEps ε,v) := by
    have heq := (hData (uEps ε,v) ⟨rfl,hv.1,hv.2.trans hretains⟩).1
    rw [← heq]
    exact hQ.2.2.2.2.2.1 _ ⟨⟨hc.1,le_rfl⟩,⟨hv.1,hv.2.trans hretains⟩⟩
  have hΩraw : Ωd ε (uEps ε,v) = O ε v := by
    calc
      Ωd ε (uEps ε,v) = Real.exp (Real.log (Ωd ε (uEps ε,v))) := (Real.exp_log hΩd).symm
      _ = Real.exp (Real.log (O ε v)) := congrArg Real.exp hlog
      _ = O ε v := Real.exp_log (Real.exp_pos (ωC ε (v-uEps ε)))
  have hvEq : uEps ε+(v-uEps ε)=v := by ring
  refine ⟨hΩraw.trans ?_,hrd.trans ?_,hφd.trans ?_⟩
  · rfl
  · simp only [rC,hvEq]
  · simp only [φC,hvEq]

end CriticalCollapse.BnChainC
