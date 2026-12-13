module

public import CriticalCollapse.Proofs.BnChainD.RetainedIncomingCorner
public import CriticalCollapse.Proofs.BnChainD.LandedCornerCompactness

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem B03265 Loc4
  Bnc04b Bnc04d SmallSet2.Unique BnChainA BnChainB BnChainC GtCt14 YClass

/-- Graph node BNC09-06. On the retained
BN-05 family, identify both closed edges with their source data and
apply landed BNC09-03 on a single square for the compact parameter
interval. The bounds include the radius lower bound at the vertex. -/
theorem bnc0906_corner_estimates_at_retained_cutoff_of_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)},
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
      D ε ⊆ Dmax ε ∧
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
    ∃ C > 0, ∃ η > 0, η ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧
      ∀ ε ∈ Icc εa εb,
      let c := uEps ε
      let Q := bncQuadrant c η
      let ω := fun p => Real.log (Ω ε p)
      uIn + η ≤ c ∧ c+η ≤ X ε ∧
      (∀ t ∈ Icc 0 η,
        r ε (c,c+t) = rbg (toUV N (c,c+t)) ∧
        φ ε (c,c+t) = (1-ε)*φbg (toUV N (c,c+t)) ∧
        ω (c,c+t) =
          (1-ε)^2 * Real.log (paperLapse N Ω2 (c,c+t) /
            partialV (b0D uIn) (fun p => rbg (toUV N p)) (c,c+t)) +
          Real.log (partialV (b0D uIn) (fun p => rbg (toUV N p)) (c,c+t)) +
          ε*(2-ε)*Real.log 2) ∧
      Inv.fieldCkNorm 2 Q (φ ε) + Inv.fieldCkNorm 2 Q ω +
        Inv.fieldCkNorm 3 Q (r ε) ≤ C ∧
      (∀ p ∈ Q, (1/4 : ℝ) ≤ -partialU Q (r ε) p ∧ -partialU Q (r ε) p ≤ 1 ∧
        (1/4 : ℝ) ≤ partialV Q (r ε) p ∧ partialV Q (r ε) p ≤ 1) ∧
      (∀ p ∈ Q, (p.2-p.1)/4 ≤ r ε p) ∧
      (∀ p ∈ Q, C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hExterior hVsharp hWidth Vcut
    κ₁ Ω r φ Dmax Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  obtain ⟨δ,hδ,hδη,hIncoming⟩ :=
    bnc0906_incoming_jets_at_retained_cutoff_of_bn05 N hn Λ hΛ huIn hu1 hV0 hbg
      hab hJ hExterior hVsharp hWidth
  obtain ⟨KC,hKC,hNorm⟩ :=
    bnc09_compact_source_cone_norm hn hΛ hab hJ huIn hu1 hV0 hbg
  obtain ⟨C,hC,η₂,hη₂,_,_,hcorner⟩ := bnc0906_quadrant_bounds_from_landed_bnc0903
    (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 hKC
  let η := min δ (η₂/2)
  have hη : 0 < η := lt_min hδ (half_pos hη₂)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηsrc := hηδ.trans hδη
  have hsize : η+η ≤ η₂ := by linarith [min_le_right δ (η₂/2)]
  have hεa : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hStar (ε : ℝ) (he : ε ∈ Icc εa εb) : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hRef (ε : ℝ) (he : ε ∈ Icc εa εb) :=
    bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn hu1 he
  have hLeft (ε : ℝ) (he : ε ∈ Icc εa εb) : uIn+η ≤ uEps ε := by
    linarith [(hRef ε he).2.1,hηsrc]
  have hCut := (bncdR_actual_cutoff_continuous hab hεa hV0 hVsharp.le
    (fun ε he => ⟨by linarith [hLeft ε he],uEps_neg (hJ he).1⟩)
    hbg.1 hExterior hWidth).1
  have hChart := bnc09_prescribed_corner_chart (q := b0c N)
    (by omega : 1 ≤ N) hΛ hab huIn hu1 hJ
  refine ⟨C,hC,η,hη,hηsrc,?_⟩
  intro ε he c Q ω
  have hRight : c+η ≤ X ε := (hChart.2.2 ε he η hηsrc _ (hCut he).1).1.le
  have hBelow : c+η < uEps εa/4 := by
    have hAnti := bn01_strictAntiOn.antitoneOn hεa (hJ he).1 he.1
    dsimp [c]
    linarith [(hRef ε he).2.2.1,hηsrc,uEps_neg hεa]
  obtain ⟨hQ,hEdge⟩ := hIncoming (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ)
    (Dmax := Dmax) hBn05 ε he η ⟨hη,hηδ⟩
  obtain ⟨_,_,hfamily⟩ := hBn05
  obtain ⟨_,hs,_,hTrace,_⟩ := hfamily ε (hStar ε he)
  let slope := partialV (b0D uIn) (fun p => rbg (toUV N p))
  let w (t : ℝ) :=
    (1-ε)^2 * Real.log (paperLapse N Ω2 (c,c+t) / slope (c,c+t)) +
      Real.log (slope (c,c+t)) + ε*(2-ε)*Real.log 2
  have htop (t : ℝ) (ht : t ∈ Icc 0 η) :
      r ε (c,c+t) = rbg (toUV N (c,c+t)) ∧
      φ ε (c,c+t) = (1-ε)*φbg (toUV N (c,c+t)) ∧ ω (c,c+t) = w t := by
    have hv : c+t ∈ Icc c (uEps εa/4) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hCv : c < uEps εa/4 := by linarith
    have hdata := bndO1_common_cone_negative_trace hn hCv hChart.2.1 (hCut he).1
      (r := fun V => rbg (c,V)) (Ω := Oold ε) (φ := fun V => (1-ε)*φbg (c,V))
      (R := fun v => rbg (toUV N (c,v))) (O := fun v => Real.exp (w (v-c)))
      (P := fun v => (1-ε)*φbg (toUV N (c,v)))
      (fun v hv => by
        have hv0 := hv.2.trans_lt hChart.2.1
        refine ⟨rfl,?_,rfl⟩
        dsimp only [Oold,bnc09PhysicalConeLapse,c]
        rw [ite_eq_left (b0Vchart_neg hv0),bnc01_power_inverse (by omega) hv0]
        dsimp only [w,slope,c]
        rw [show uEps ε+(v-uEps ε)=v by ring]) (c+t) hv
    obtain ⟨hΩ,hr,hφ⟩ := hTrace (c,c+t)
      ⟨rfl,hv.1,by linarith [ht.2]⟩
    have htEq : c+t-c = t := by ring
    exact ⟨hr.trans hdata.1,hφ.trans hdata.2.2,
      (congrArg Real.log hΩ).trans (by
        simpa only [Real.log_exp,htEq,Ωd,inv,X,chart,Function.comp_apply,Vcut,c] using hdata.2.1)⟩
  have hs2 : IsDoubleNullSolution 2 Λ Q (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,hu,hΩ,hr,hφ,hpos,heq⟩ := hs
    exact Model2.isDoubleNullSolution_mono
      ⟨by decide,hu,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
        hφ.of_le (by norm_num),hpos,heq⟩ hQ (bnc0904_closed_calculus c hη).1
  obtain ⟨hr,hφ,hw,_,_,_,hNormBound⟩ := hNorm η hη hηsrc ε he
  have eqr : EqOn (fun t => rbg (toUV N (c,c+t))) (fun t => r ε (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).1.symm
  have eqφ : EqOn (fun t => (1-ε)*φbg (toUV N (c,c+t))) (fun t => φ ε (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).2.1.symm
  have eqw : EqOn w (fun t => ω (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).2.2.symm
  have normCongr {f g : ℝ → ℝ} {j : ℕ} (h : EqOn f g (Icc 0 η)) :
      ckNorm j η f = ckNorm j η g := by
    unfold ckNorm
    congr 1
    ext x
    constructor
    · rintro ⟨l,hl,t,ht,rfl⟩
      exact ⟨l,hl,t,ht,by rw [iteratedDerivWithin_congr h ht]⟩
    · rintro ⟨l,hl,t,ht,rfl⟩
      exact ⟨l,hl,t,ht,by rw [iteratedDerivWithin_congr h ht]⟩
  have hK : ckNorm 3 η (fun t => φ ε (c,c+t)) +
      ckNorm 3 η (fun t => ω (c,c+t)) +
      ckNorm 4 η (fun t => r ε (c,c+t)) ≤ KC + 1 := by
    rw [← normCongr eqr,← normCongr eqφ,← normCongr eqw]
    exact hNormBound.trans (by linarith)
  exact ⟨hLeft ε he,hRight,htop,
    (hcorner η hη hsize ε he _ _ _ hs2 hEdge
      (hφ.congr eqφ.symm) (hw.congr eqw.symm) (hr.congr eqr.symm) hK).1⟩

end CriticalCollapse.BnChainD
