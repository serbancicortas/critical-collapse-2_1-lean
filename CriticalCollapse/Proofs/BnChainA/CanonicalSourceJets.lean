module

public import CriticalCollapse.Proofs.BnChainA.CornerFromLandedSolution
public import CriticalCollapse.Proofs.BnChainA.CanonicalSmooth
public import CriticalCollapse.Proofs.Prio9.TriangleCompatibility

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4 CentreExt B03265 Gcc258 SmallSet2.Unique Bnc238
open B0 B0x287 Elem B0ChainB Prio9
open scoped ContDiff Pointwise

/-- Graph node BN-06, canonical-reference form. The complete corner conclusion is
proved against the EXACT canonical Sigma used by cutoff approximation.
The source radius and scalar traces are identified on the closed interval;
all shifts of within-interval derivatives, reference smoothness and centre
normalization are derived internally from one full global SOL conclusion. -/
theorem bn06_canonical_cone_jets {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb ε ε₂ εStar H : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hV0 : 0 < V0) (hε : ε ∈ Icc εa εb)
    (hH : 0 < H) (hHη : H ≤ bncCornerEta0 (b0c n) Λ uIn εa εb)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsolution : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    {rC φC ωC : ℝ → ℝ}
    (hrC : ∀ y ∈ Icc 0 H, rC y=r (toUV n (uEps ε,uEps ε+y)))
    (hφC : ∀ y ∈ Icc 0 H, φC y=(1-ε)*φ (toUV n (uEps ε,uEps ε+y)))
    (hωC : ContDiffOn ℝ 3 ωC (Icc 0 H)) (hω0 : ωC 0=0)
    (hRay : ∀ y ∈ Icc 0 H,
      derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y =
      iteratedDerivWithin 2 rC (Icc 0 H) y+
        rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) :
    let c := uEps ε
    let X := bncCornerSigma (b0c n) Λ uIn εa εb ε
    let φS := fun y => toNullField X.2.2 (c,c+y)
    let rS := fun y => toNullField X.1 (c,c+y)
    let ωS := fun y => toNullField X.2.1 (c,c+y)
    (∀ j ≤ 5, iteratedDerivWithin j φC (Icc 0 H) 0 = iteratedDerivWithin j φS (Icc 0 H) 0) ∧
    (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0 = iteratedDerivWithin j rS (Icc 0 H) 0) ∧
    (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc 0 H) 0 = iteratedDerivWithin j ωS (Icc 0 H) 0) ∧
    (iteratedDerivWithin 5 rC (Icc 0 H) 0-iteratedDerivWithin 5 rS (Icc 0 H) 0 =
      (3*|Λ|/16)*ε*(2-ε)*(b0c n)^2/c^2 ∧
      iteratedDerivWithin 5 rC (Icc 0 H) 0 ≠ iteratedDerivWithin 5 rS (Icc 0 H) 0) := by
  intro c X φS rS ωS
  let η0 := bncCornerEta0 (b0c n) Λ uIn εa εb
  let T := centreTriangle (c-η0) (c+η0)
  have hq := (b0Par_c_pos n hn).le
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval (q := b0c n) hΛ hab hJ huIn huIn1 hε
  have hc : c < 0 := uEps_neg (hJ hε).1
  have hδ : 0 < 2*η0 := by positivity
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn1 hδ hlo htop
  have hd := hwidth.trans (min_le_left _ _)
  obtain ⟨hX,cf,cw,cr⟩ := bnc0901S_sigma_spec hΛ hδ hd hF hn2
  change X ∈ classUJ Λ (bncCentreDatum (b0c n) ε) (c-η0) (2*η0) at hX
  have eend : c-η0+2*η0=c+η0 := by ring
  have cS := bnc09RpLoc_reference_smooth hq hΛ hab hJ huIn huIn1 hε
    (bnc09RpLoc_actual_datum_radius hn (hJ ⟨le_rfl,hab⟩).1)
  change ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) T ∧
    ContDiffOn ℝ ∞ (toNullField X.1) T ∧ ContDiffOn ℝ ∞ (toNullField X.2.2) T at cS
  have hsS := GtMisc.gt19_solution_two (gtContC_nullSolution (k := 3) (by norm_num)
    hΛ hδ hX cr cw cf)
  have hdataS := LocexFrozen208.hasCenterData_of_classUJ hΛ hδ hX (fun t ht => by
    have ht0 : t < 0 := ht.2.trans_lt (htop.trans_lt (by linarith))
    exact ((differentiableAt_id.neg).log (neg_ne_zero.mpr ht0.ne)).const_mul _)
  rw [eend] at hsS hdataS
  have hdatum : bncCentreDatum (b0c n) ε = (fun t => (1-ε)*(-(b0c n)*Real.log (-t))) := by
    funext t; unfold bncCentreDatum; ring
  rw [hdatum] at hdataS
  have mono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hsolution
  obtain ⟨paper,dv,mass⟩ := bn06_backgroundChart hn huIn hV0 hsolution.1
  have paper2 := GtMisc.gt19_solution_two paper
  have centre := bn06_backgroundCentreData paper2
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).1)
    (fun t ht => by rw [dv (t,t) ⟨ht.1,le_rfl,ht.2⟩]; exact (hsolution.2.2 t ht).2.2.2)
    (fun t ht => by rw [mass (t,t) ⟨ht.1,le_rfl,ht.2⟩]; exact (hsolution.2.2 t ht).2.1)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).2.2.1)
    (fun p hp => (mono p hp).2.2)
  have sub : T ⊆ b0D uIn := fun p hp =>
    ⟨hlo.trans hp.1,hp.2.1,hp.2.2.trans_lt (by linarith : c+η0<0)⟩
  have huT := uniqueDiffOn_centreTriangle (by linarith : c-η0<c+η0)
  have hsT := Model2.isDoubleNullSolution_mono paper2 sub huT
  have hdT := LocRi191.hasCenterData_restrict paper2 centre sub huT
  have smoothW : ContDiffOn ℝ ∞ (paperLapse n Ω2) T :=
    (contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).1)).mono sub
  have smoothR : ContDiffOn ℝ ∞ (fun p => r (toUV n p)) T :=
    (contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).2.1)).mono sub
  have smoothP : ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) T :=
    (contDiffOn_infty.mpr (fun k => (hsolution.2.1 k).2.2)).mono sub
  have translate : -c +ᵥ Icc c (c+H)=Icc (0:ℝ) H := by
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem,neg_neg,vadd_eq_add,mem_Icc]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1,hh.2]
  have shift (f : ℝ → ℝ) (j : ℕ) (v : ℝ) :
      iteratedDerivWithin j (fun t => f (t-c)) (Icc c (c+H)) v =
        iteratedDerivWithin j f (Icc 0 H) (v-c) := by
    rw [iteratedDerivWithin_comp_sub_const,translate]
  have dshift (f : ℝ → ℝ) (v : ℝ) :
      derivWithin (fun t => f (t-c)) (Icc c (c+H)) v = derivWithin f (Icc 0 H) (v-c) := by
    simpa only [iteratedDerivWithin_one] using shift f 1 v
  have maps : MapsTo (fun t => t-c) (Icc c (c+H)) (Icc 0 H) :=
    fun v hv => ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hε1 : ε < 1 := hε.2.trans_lt (bnc0901S_compact_upper hab hJ).2
  have jets := bn06_cornerCompatibility_of_smoothSolutions hH (by linarith : c-η0 ≤ c)
    (by linarith : c+H ≤ c+η0) hc hΛ (hJ hε).1 (by linarith : ε<2)
    (b0Par_c_pos n hn).ne' hsT hsS hdT hdataS smoothR smoothW smoothP cS.2.1 cS.1 cS.2.2
    (rC := fun v => rC (v-c)) (φC := fun v => φC (v-c)) (ωC := fun v => ωC (v-c))
    (fun v hv => by simpa [c] using hrC (v-c) (maps hv))
    (fun v hv => by simpa [c] using hφC (v-c) (maps hv))
    (hωC.comp (by fun_prop) maps) (by simpa only [sub_self] using hω0)
    (fun v hv => by simpa only [dshift,shift] using hRay (v-c) (maps hv))
  have shiftI : c +ᵥ Icc (0:ℝ) H=Icc c (c+H) := by
    change (fun y : ℝ => c+y) '' Icc 0 H=Icc c (c+H)
    simpa only [add_zero] using image_const_add_Icc c 0 H
  have unshift (f : ℝ → ℝ) (j : ℕ) :
      iteratedDerivWithin j (fun y => f (c+y)) (Icc 0 H) 0 =
        iteratedDerivWithin j f (Icc c (c+H)) c := by
    rw [iteratedDerivWithin_comp_const_add,shiftI]
    simp only [add_zero]
  have logexp : (fun v => Real.log (Real.exp (toNullField X.2.1 (c,v)))) =
      (fun v => toNullField X.2.1 (c,v)) := funext (fun _ => Real.log_exp _)
  simp only [shift,sub_self,logexp] at jets
  have er (j : ℕ) : iteratedDerivWithin j rS (Icc 0 H) 0 =
      iteratedDerivWithin j (fun v => toNullField X.1 (c,v)) (Icc c (c+H)) c := unshift (fun v => toNullField X.1 (c,v)) j
  have ep (j : ℕ) : iteratedDerivWithin j φS (Icc 0 H) 0 =
      iteratedDerivWithin j (fun v => toNullField X.2.2 (c,v)) (Icc c (c+H)) c := unshift (fun v => toNullField X.2.2 (c,v)) j
  have ew (j : ℕ) : iteratedDerivWithin j ωS (Icc 0 H) 0 =
      iteratedDerivWithin j (fun v => toNullField X.2.1 (c,v)) (Icc c (c+H)) c := unshift (fun v => toNullField X.2.1 (c,v)) j
  exact ⟨fun j hj => (jets.1 j hj).trans (ep j).symm,
    fun j hj => (jets.2.1 j hj).trans (er j).symm,
    fun j hj => (jets.2.2.1 j hj).trans (ew j).symm,
    by simpa only [er] using jets.2.2.2⟩

end CriticalCollapse.BnChainA
