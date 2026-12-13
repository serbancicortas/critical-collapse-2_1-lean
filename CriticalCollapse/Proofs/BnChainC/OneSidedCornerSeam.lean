module

public import CriticalCollapse.Proofs.BnChainA.LandedSourceFamilies
public import CriticalCollapse.Proofs.BnChainC.CornerClass
public import CriticalCollapse.Proofs.BnChainC.SeamPolygon
public import CriticalCollapse.Proofs.BnChainC.SourceCornerGeometry
public import CriticalCollapse.Proofs.BnChainC.NearCentreAssembly
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Filter Topology YClass GtCt14 Loc4Thm171 Bnc04b Bnc04c Bnc04d Bnc04e Bnc181
open B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2 B0 B0x287 Elem B0ChainB BnChainA

/-- Graph nodes BNC09-Rp-ID, BNC09-THM and BNC09-10: identify the two one-sided solutions with the landed
mixed-corner solution near the vertex, then propagate the matching
regularity to the entire closed seam. BN-05(a) is used in its
one-sided reading across the ray `v = uEps ε`. -/
theorem bnc0910_from_landed_corner_of_one_sided_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
    {uIn V0 : ℝ} (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hbg :
    IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma N u)=0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 r (u,b0VGamma N u)=0 ∧
        φ (u,b0VGamma N u)=-b0c N*Real.log (-u) ∧
        partialV (b0P N uIn V0) r (u,b0VGamma N u)/
          (2*(N:ℝ)*|b0VGamma N u|^(2*(N:ℝ)-1))=1/2) :
    ∀ {KC εa εb ε₂ εStar : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) → 0 ≤ KC →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
    ∀ (rC ωC φC : ℝ → ℝ → ℝ)
      (_hrC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 4 (rC ε) (Icc 0 H))
      (_hωC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (ωC ε) (Icc 0 H))
      (_hφC : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ 3 (φC ε) (Icc 0 H))
      (_hωC0 : ∀ ε ∈ Icc εa εb, ωC ε 0=0)
      (_hrC0 : ∀ ε ∈ Icc εa εb, derivWithin (rC ε) (Icc 0 H) 0=1/2)
      (_hK : ∀ ε ∈ Icc εa εb, ckNorm 3 H (φC ε)+ckNorm 3 H (ωC ε)+ckNorm 4 H (rC ε) ≤ KC)
    (_hrData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      rC ε y=r (toUV N (uEps ε,uEps ε+y)))
    (_hφData : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      φC ε y=(1-ε)*φ (toUV N (uEps ε,uEps ε+y)))
    (_hRayC : ∀ ε ∈ Icc εa εb, ∀ y ∈ Icc 0 H,
      derivWithin (ωC ε) (Icc 0 H) y*derivWithin (rC ε) (Icc 0 H) y =
      derivWithin (derivWithin (rC ε) (Icc 0 H)) (Icc 0 H) y+
        rC ε y*(derivWithin (φC ε) (Icc 0 H) y*derivWithin (φC ε) (Icc 0 H) y))
    ,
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
    ∀ {κ₁ : ℝ} {X : ℝ → ℝ} {Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
      {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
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
    (_hRetainsCorner : c+δ ≤ X ε)
    (_hDef6Corner : ∀ v ∈ Icc c (c+δ),
      Ωd ε (c,v)=Real.exp (ωC ε (v-c)) ∧ rd ε (c,v)=rC ε (v-c) ∧
        φd ε (c,v)=φC ε (v-c)),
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
  intro KC εa εb ε₂ εStar P hab hJ hKC
  obtain ⟨C,hC,H,hH,hH0,hHwidth,δ,hδ,hδH,assemble⟩ := bnc09RpLoc_of_inputs
    (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 hKC
  refine ⟨C,hC,H,hH,hH0,hHwidth,δ,hδ,hδH,?_⟩
  intro rC ωC φC hrC hωC hφC hωC0 hrC0 hK hrData hφData hRayC ε hε
  have jets (e : ℝ) (he : e ∈ Icc εa εb) :=
    bn06_canonical_cone_jets hn hΛ hab hJ huIn hu1 hV0 he hH hH0 hbg
      (hrData e he) (hφData e he) (hωC e he) (hωC0 e he) (by
        simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
          iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC e he)
  obtain ⟨R,W,F,hsol,hw,hnorm,htop,hrS,hwS,hfS,hcone,hcentre,hpositive,hunique⟩ :=
    assemble rC ωC φC hrC hωC hφC hωC0 hrC0 hK jets hRayC ε hε
  refine ⟨R,W,F,hsol,hw,hnorm,htop,hrS,hwS,hfS,hcone,hcentre,hpositive,hunique,?_⟩
  intro κ₁ X Dv initialXi initialV Ω r φ Ωv rv φv Ωd rd φd hBn05 hRetainsCorner hDef6Corner
  have hsmall : δ ≤ min (bncLeftWidth (b0c N) Λ uIn εa εb/2) (|Elem.uEps εa|/2) :=
    hδH.trans hH0
  have hLeft := (bnc09_source_corner_embedding hε hJ huIn hu1 hδ hsmall
    (show (0 : ℝ) ≤ 0 from le_rfl)).1
  have hEmbed : bnc04Domain (Elem.uEps ε-δ) (Elem.uEps ε) (Elem.uEps ε+δ) ⊆
      bnc04Domain uIn (Elem.uEps ε) (X ε) := fun _ hp =>
    ⟨hLeft.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hRetainsCorner⟩
  have heStar : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨(hJ hε).1, (hJ hε).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨_, _, hB⟩ := hBn05
  obtain ⟨hsL, hsR, _, htrace, hcenter, _, _, hpositive, _, _, _⟩ := hB ε heStar
  let c := Elem.uEps ε
  have hTsub : centreTriangle (c-δ) c ⊆ centreTriangle uIn c :=
    fun _ hp => ⟨hLeft.trans hp.1, hp.2⟩
  have hQsub : bnc09Quadrant c δ ⊆ Icc uIn c ×ˢ Icc c (X ε) :=
    fun _ hp => ⟨⟨hLeft.trans hp.1.1, hp.1.2⟩, ⟨hp.2.1, hp.2.2.trans hRetainsCorner⟩⟩
  have hTdom : centreTriangle uIn c ⊆ bnc04Domain uIn c (X ε) :=
    fun _ hp => ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1,
      hp.2.2.trans (by linarith [hRetainsCorner])⟩
  have hQdom : Icc uIn c ×ˢ Icc c (X ε) ⊆ bnc04Domain uIn c (X ε) :=
    fun _ hp => ⟨hp.1.1, hp.1.2, hp.1.2.trans hp.2.1, hp.2.2⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ bnc04Domain uIn c (X ε)) (hlt : p.1 < p.2) :=
    hpositive p hp (show p.1 ≠ p.2 from hlt.ne)
  have hTdiff := uniqueDiffOn_centreTriangle (show c-δ < c by linarith)
  have hT := Model2.isDoubleNullSolution_mono hsL hTsub hTdiff
  have hQ := Model2.isDoubleNullSolution_mono hsR hQsub (uniqueDiffOn_bnc09Quadrant hδ)
  have hTexp := GarfProv.solution_congr
    (Q := fun p => Real.exp (Real.log (Ω ε p)))
    (fun p hp => Real.exp_log (hT.2.2.2.2.2.1 p hp))
    (fun _ _ => rfl) (fun _ _ => rfl) (GtMisc.gt19_solution_two hT)
  have hQclass := bnc09RpId_quadrant_class hδ (GtMisc.gt19_solution_two hQ)
    (fun p hp hne => hpos p (hQdom (hQsub hp)) (by
      by_contra! h
      apply hne
      exact Prod.ext (le_antisymm hp.1.2 (hp.2.1.trans h))
        (le_antisymm (h.trans hp.1.2) hp.2.1)))
  have hcen (t : ℝ) (ht : t ∈ Icc (c-δ) c) :
      r ε (t,t)=0 ∧ partialV (centreTriangle (c-δ) c) (r ε) (t,t)=1/2 ∧
      Real.log (Ω ε (t,t))=0 ∧ φ ε (t,t)=bncCentreDatum (b0c N) ε t := by
    have hp : (t,t) ∈ centreTriangle (c-δ) c := ⟨ht.1, le_rfl, ht.2⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hcenter (t,t) ⟨hTdom (hTsub hp),rfl⟩
    refine ⟨hr,?_,by rw [hΩ, Real.log_one],?_⟩
    · rw [Model2.partialV_subset hTsub hTdiff hp
        (hsL.2.2.2.1.differentiableOn (by norm_num) _ (hTsub hp))]
      exact hrv
    · rw [hφ]
      unfold bncCentreDatum
      ring
  have hconeB (v : ℝ) (hv : v ∈ Icc c (c+δ)) :
      r ε (c,v)=rC ε (v-c) ∧ Real.log (Ω ε (c,v))=ωC ε (v-c) ∧
        φ ε (c,v)=φC ε (v-c) := by
    obtain ⟨hΩ, hr, hφ⟩ := htrace (c,v) (⟨rfl,hv.1,hv.2.trans hRetainsCorner⟩)
    obtain ⟨hΩd, hrd, hφd⟩ := hDef6Corner v hv
    exact ⟨hr.trans hrd, by rw [hΩ, hΩd, Real.log_exp], hφ.trans hφd⟩
  have hid := hunique (r ε) (fun p => Real.log (Ω ε p)) (φ ε) hTexp
    (fun p hp => hpos p (hTdom (hTsub hp))) hcen hQclass hconeB
  have hΩK : ContDiffOn ℝ 3 (Ω ε) (bnc04Domain (c-δ) c (c+δ)) := by
    apply hw.exp.congr
    intro p hp
    rw [← (hid p hp).2.1]
    rcases le_total p.2 c with hv | hv
    · exact (Real.exp_log (hsL.2.2.2.2.2.1 p
        (hTsub ⟨hp.1, hp.2.2.1, hv⟩))).symm
    · exact (Real.exp_log (hsR.2.2.2.2.2.1 p
        (hQsub ⟨⟨hp.1,hp.2.1⟩,⟨hv,hp.2.2.2⟩⟩))).symm
  have hident : EqOn (r ε) R (bnc04Domain (c-δ) c (c+δ)) ∧
      EqOn (fun p => Real.log (Ω ε p)) W (bnc04Domain (c-δ) c (c+δ)) ∧
      EqOn (φ ε) F (bnc04Domain (c-δ) c (c+δ)) :=
    ⟨fun p hp => (hid p hp).1, fun p hp => (hid p hp).2.1, fun p hp => (hid p hp).2.2⟩
  have smooth := bnc0910_on_polygon hδ hLeft hRetainsCorner hsL hsR
    (fun p hp => hpos p (hTdom hp)) (fun p hp => hpos p (hQdom hp)) hΩK
    (hsol.2.2.2.1.congr hident.1) (hsol.2.2.2.2.1.congr hident.2.2)
  have hunion : centreTriangle uIn c ∪ (Icc uIn c ×ˢ Icc c (X ε)) =
      bnc04Domain uIn c (X ε) := by
    apply Subset.antisymm (union_subset hTdom hQdom)
    intro p hp
    rcases le_total p.2 c with hv | hv
    · exact Or.inl ⟨hp.1,hp.2.2.1,hv⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,⟨hv,hp.2.2.2⟩⟩
  have hs : IsDoubleNullSolution 3 Λ (bnc04Domain uIn c (X ε)) (Ω ε) (r ε) (φ ε) := by
    rw [← hunion]
    exact B0ChainA.glue_solution_of_regular_union hsL hsR
      (by rw [hunion]; exact smooth.2.2.2) (by rw [hunion]; exact smooth.2.2.1)
      (by rw [hunion]; exact smooth.1)
  have hsExp := GarfProv.solution_congr
    (Q := fun p => Real.exp (Real.log (Ω ε p)))
    (fun p hp => Real.exp_log (hs.2.2.2.2.2.1 p hp))
    (fun _ _ => rfl) (fun _ _ => rfl) hs
  have hcenD (t : ℝ) (ht : t ∈ Icc uIn c) :
      r ε (t,t)=0 ∧ partialV (bnc04Domain uIn c (X ε)) (r ε) (t,t)=1/2 ∧
      Real.exp (Real.log (Ω ε (t,t)))=1 ∧ φ ε (t,t)=bncCentreDatum (b0c N) ε t := by
    have hp : (t,t) ∈ centreTriangle uIn c := ⟨ht.1,le_rfl,ht.2⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hcenter (t,t) ⟨hTdom hp,rfl⟩
    refine ⟨hr,?_,by rw [hΩ,Real.log_one,Real.exp_zero],?_⟩
    · rw [← Model2.partialV_subset hTdom hsL.2.1 hp
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTdom hp))]
      exact hrv
    · rw [hφ]
      unfold bncCentreDatum
      ring
  have bounds := bnc09Thm_of_identified_corner
    ⟨hδ,hsol,hw,htop,hrS,hwS,hfS,hcone,hunique⟩ (b0Par_c_pos N hn).le hΛ hu1 rfl hε hJ
    (bnc0901B_source_width (q := b0c N) (Λ := Λ) hab huIn hu1 hJ)
    le_rfl hsExp (fun p hp => hpos p (hTdom hp)) hcenD hEmbed hident
  exact ⟨hident,bounds,smooth⟩

end CriticalCollapse.BnChainC
