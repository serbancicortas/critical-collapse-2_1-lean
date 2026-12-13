module

public import CriticalCollapse.Proofs.BnChainC.ExplicitAmbientCorner
public import CriticalCollapse.Proofs.BnChainC.ClosedFirstRows
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem B03265 Loc4 Bnc04b SmallSet2.Unique BnChainA BnChainB

private theorem bnc09_cutoff_in_range {n : ℕ} {Λ uIn V0 εa εb ε₂ εStar Vsharp : ℝ}
    {P : ℝ → Prop} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    (hbg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hExterior : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p)
    (hVsharp : 0 ≤ Vsharp)
    (hWidth : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0) :
    MapsTo (fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vsharp)
      (Icc εa εb) (Icc 0 V0) := by
  have hea := (hJ ⟨le_rfl, hab⟩).1
  have huSmall : -1 < uIn := lt_of_lt_of_le (neg_lt_neg hu1) (neg_abs_le uIn)
  have hc (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 := by
    have he := hJ hε
    have hεCone := he.2
    unfold bncFamilyCutoff at hεCone
    have hε1 := hεCone.trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨((bn01_between_iff huIn huSmall he.1).mpr hε1).1.le,uEps_neg he.1⟩
  exact (bncdR_actual_cutoff_continuous hab hea hV0 hVsharp hc hbg hExterior hWidth).1

/-- Graph nodes BNC09-Rp-ID and BNC09-THM.
The backward chart ends at the inverse image of the fixed retained width.
The compact choice of corner solution, the identification and the
near-centre estimates use the complete BN-05 input on that chart. -/
theorem bnc09_identification_and_bounds_at_retained_width_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ {εa εb ε₂ εStar Vsharp : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    (∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p) →
    0 < Vsharp →
    (∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV N uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV N uIn V0 Ω2 rbg ε) (Icc 0 V0) Vsharp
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
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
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
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c N)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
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
       (∀ w : List Bool, w.length=4 → |wordPartial D w (r ε) p| ≤ 8*KL+CQ)) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hExterior hVsharp hWidth Vcut
  have hVcut := bnc09_cutoff_in_range huIn hu1 hV0 hab hJ hbg.1 hExterior hVsharp.le hWidth
  obtain ⟨C,hC,δ,hδ,hδη,assemble⟩ :=
    bnc09_from_ambient_bn05_on_explicit_cone N hn Λ hΛ huIn hu1 hV0 hbg hab hJ
  refine ⟨C,hC,δ,hδ,hδη,?_⟩
  intro slope rC φC ωC ε hε c X rS ωS φS
  obtain ⟨R,W,F,hs,hw,hnorm,hjets,hr,hω,hφ,htrace,hcentre,hpos,hunique,transfer⟩ :=
    assemble ε hε
  refine ⟨R,W,F,hs,hw,hnorm,hjets,hr,hω,hφ,htrace,hcentre,hpos,hunique,?_⟩
  intro κ₁ Ω r φ Oold chart Xcut Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  exact transfer (Vcut := Vcut) hBn05 (hVcut hε).1

/-- Graph node BNC09-10.
Seam regularity from the two closed sides extends to the incoming endpoint
of the polygon defined by the actual outgoing coordinate and fixed width. -/
theorem bnc0910_at_retained_width_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ {εa εb ε₂ εStar Vsharp : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    (∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p) →
    0 < Vsharp →
    (∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV N uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV N uIn V0 Ω2 rbg ε) (Icc 0 V0) Vsharp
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
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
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
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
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
  intro εa εb ε₂ εStar Vsharp P hab hJ hExterior hVsharp hWidth Vcut
  have hVcut := bnc09_cutoff_in_range huIn hu1 hV0 hab hJ hbg.1 hExterior hVsharp.le hWidth
  obtain ⟨C,hC,δ,hδ,hδη,assemble⟩ :=
    bnc0910_on_explicit_source_cone_of_bn05 N hn Λ hΛ huIn hu1 hV0 hbg hab hJ
  refine ⟨C,hC,δ,hδ,hδη,?_⟩
  intro slope rC φC ωC ε hε c X rS ωS φS
  obtain ⟨R,W,F,hs,hw,hnorm,hjets,hr,hω,hφ,htrace,hcentre,hpos,hunique,transfer⟩ :=
    assemble ε hε
  refine ⟨R,W,F,hs,hw,hnorm,hjets,hr,hω,hφ,htrace,hcentre,hpos,hunique,?_⟩
  intro κ₁ Ω r φ Oold chart Xcut Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  exact transfer (Vcut := Vcut) hBn05 (hVcut hε).1

/-- Graph node BNC09-01B.
Every closed source triangle is identified with the centre solution, and
the strip estimates hold in the chart ending at the physical retained cut. -/
theorem bnc0901B_at_retained_width_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ {εa εb ε₂ εStar Vsharp : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    (∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p) →
    0 < Vsharp →
    (∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV N uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV N uIn V0 Ω2 rbg ε) (Icc 0 V0) Vsharp
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ},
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
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c N)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
    let δ := bncLeftWidth (b0c N) Λ uIn εa εb
    let K := max (bncKL3 (bncFamilyRadius (b0c N) Λ εa) (bncA2 (b0c N) εa) (bncA3 (b0c N) εa))
      (4*(1+bncA2 (b0c N) εa))
    0 < δ ∧ ∀ ε ∈ Icc εa εb,
      (∀ a d : ℝ, 0 < d → d ≤ δ → uIn ≤ a → a+d ≤ Elem.uEps ε →
        let S := bncSigma Λ (bncCentreDatum (b0c N) ε) a d
        EqOn (Ω ε) (fun p => Real.exp (toNullField S.2.1 p)) (centreTriangle a (a+d)) ∧
        EqOn (r ε) (toNullField S.1) (centreTriangle a (a+d)) ∧
        EqOn (φ ε) (toNullField S.2.2) (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 3 (φ ε) (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω ε p)) (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 4 (r ε) (centreTriangle a (a+d))) ∧
      (∀ p ∈ leftStrip uIn (Elem.uEps ε) δ,
        let D := bnc04Domain uIn (Elem.uEps ε) (X ε)
        (|partialU D (partialU D (φ ε)) p|+
          |partialU D (partialU D (partialV D (φ ε))) p|+
          |partialU D (partialU D (partialU D (φ ε))) p| ≤ 8*K) ∧
        (∀ w : List Bool, w.length=3 →
          |wordPartial D w (φ ε) p|+|wordPartial D w (fun z => Real.log (Ω ε z)) p| ≤ 8*K) ∧
        (∀ w : List Bool, w.length=4 → |wordPartial D w (r ε) p| ≤ 8*K)) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hExterior hVsharp hWidth Vcut
    κ₁ Ω r φ Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  have hVcut := bnc09_cutoff_in_range huIn hu1 hV0 hab hJ hbg.1 hExterior hVsharp.le hWidth
  have hea := (hJ ⟨le_rfl,hab⟩).1
  have hX (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ X ε :=
    (bncdThm_common_cut_after_centre (show 1 ≤ N by omega) hea hε.1 (hVcut hε).1).le
  obtain ⟨hδ,hStrip⟩ :=
    bnc0901B_source_export (b0Par_c_pos N hn).le hΛ hab huIn hu1 hJ hX hBn05
  refine ⟨hδ,fun ε hε => ⟨?_,(hStrip ε hε).2⟩⟩
  intro a d hd hdwidth ha hdend
  exact bnc0901B_of_bn05 (b0Par_c_pos N hn).le hΛ hu1 hJ hd hdwidth hX hBn05 ε hε a ha hdend

end CriticalCollapse.BnChainC
