module

public import CriticalCollapse.Proofs.Prio9.UniformApproximants
public import CriticalCollapse.Proofs.Prio9.UniformLimit
public import CriticalCollapse.Proofs.Prio9.GeneralCentreData
public import CriticalCollapse.Proofs.Prio9.CutoffApproximation
public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.BnChainA.MixedAssembly
public import CriticalCollapse.Proofs.BnChainA.ApproximantRestriction
public import CriticalCollapse.Proofs.BnChainA.ApproximationChoices

@[expose] public section
namespace CriticalCollapse.Prio9
open Set Filter Topology B03265 BnChainA Bnc04b Bnc04d Bnc181 Bnc293 GGGou2 CentreExt
open SmallSet2.Unique YClass

/-- Graph node BN-07, uniform reference controls: ALL constants and widths
are chosen before the coordinate, datum and reference fields.
Analytic construction for general-reference existence.
Starting from an actual normalized C3 reference germ, construct the
cutoff sequence, every marched approximant, its uniform bound, the limit,
the pasted solution and full frozen centre data. Only source compatibility
orders 3/4 are needed. The datum a is arbitrary; no logarithmic family or
fifth-radius mismatch occurs. This is an analytic helper: constructing
this reference from the original one-sided source datum is separate. -/
theorem bn07_uniformReferenceExistence {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ H : ℝ, 0 < H ∧ H ≤ η0 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧
    ∀ (c : ℝ) (a : ℝ → ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hdS : HasCenterData (centreTriangle (c-η0) (c+η0)) a
      (fun p => Real.exp (ωS p)) rS φS)
    (_hrS : ∀ p ∈ centreTriangle (c-η0) (c+η0), (p.2-p.1)/4 ≤ rS p)
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL)
    (_n3 : Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 H) → ContDiffOn ℝ 3 ωC (Icc 0 H) →
      ContDiffOn ℝ 3 φC (Icc 0 H) →
      ωC 0=0 → derivWithin rC (Icc 0 H) 0=1/2 →
      ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC →
      (∀ j ≤ 3, iteratedDerivWithin j φC (Icc 0 H) 0=
        iteratedDerivWithin j (fun y => φS (c,c+y)) (Icc 0 H) 0) →
      (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0=
        iteratedDerivWithin j (fun y => rS (c,c+y)) (Icc 0 H) 0) →
      (∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y=
        derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
          rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) →
      ∃ W R F : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (bnc04Domain (c-δ) c (c+δ)) W R F ∧
        HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W R F ∧
        EqOn W (fun p => Real.exp (ωS p)) (centreTriangle (c-δ) c) ∧
        EqOn R rS (centreTriangle (c-δ) c) ∧ EqOn F φS (centreTriangle (c-δ) c) ∧
        (∀ y ∈ Icc 0 δ, W (c,c+y)=Real.exp (ωC y) ∧ R (c,c+y)=rC y ∧ F (c,c+y)=φC y) ∧
        ∀ W' R' F' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W' R' F' →
          HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W' R' F' →
          (∀ y ∈ Icc 0 δ, W' (c,c+y)=Real.exp (ωC y) ∧ R' (c,c+y)=rC y ∧ F' (c,c+y)=φC y) →
          EqOn W' W (bnc04Domain (c-δ) c (c+δ)) ∧
          EqOn R' R (bnc04Domain (c-δ) c (c+δ)) ∧
          EqOn F' F (bnc04Domain (c-δ) c (c+δ)) := by
  classical
  obtain ⟨C,hC,H,hH,hH0,hwidth,G,hG,hGH,march⟩ :=
    bn07_uniformApproximants hΛ hη0 hKC hKL
  obtain ⟨δ,hδ,hδG,limit⟩ := bn07_uniformLimit (Λ := Λ) hC hG (hGH.trans hH0)
  have hδH : δ ≤ H := hδG.trans hGH
  refine ⟨H,hH,hH0,δ,hδ,hδH,?_⟩
  intro c a rS ωS φS hsS hdS hrS n2 n3 rC ωC φC cr cw cp w0 r0 norm jp jr ray
  let T := centreTriangle (c-η0) (c+η0)
  have hcc : (c,c) ∈ T := ⟨by linarith,le_rfl,by linarith⟩
  have hz : rS (c,c)=0 := ((hdS.1 (c,c) hcc).2).2 rfl
  have hv := (hdS.2 (c,c) hcc rfl).1
  have hu : partialU T rS (c,c)=-(1/2:ℝ) := by
    have he : {t : ℝ | (t,t) ∈ T}=Icc (c-η0) (c+η0) := by
      ext t; simp [T,centreTriangle]
    have hd : UniqueDiffWithinAt ℝ {t : ℝ | (t,t) ∈ T} c := by
      rw [he]
      exact uniqueDiffOn_Icc (by linarith) c ⟨by linarith,by linarith⟩
    have hh := partialU_eq_neg_half_of_centre
      (hsS.2.2.2.1.differentiableOn (by norm_num) _ hcc)
      (fun t ht => ((hdS.1 (t,t) ht).2).2 rfl) hcc hd hv
    linarith only [hh]
  have march := march c rS ωS φS hsS hz hu hv hrS n2 n3
  have limit := limit c rS ωS φS hsS hz hu hv
  obtain ⟨χ,hχ,hχnear,hχfar⟩ := bnc09RpLoc_cutoff_choice
  obtain ⟨ρ,hρ,hρH,_,hρlim⟩ := bnc09RpLoc_scale_choice hH
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) T := by
    intro y hy
    exact ⟨by linarith,by linarith [hy.1],by linarith [hy.2]⟩
  have ws : ContDiffOn ℝ 3 ωS T := by
    have hh := hsS.2.2.1.log (fun p _ => (Real.exp_pos (ωS p)).ne')
    have he : (fun p => Real.log (Real.exp (ωS p))) = ωS := funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have sw : ContDiffOn ℝ 3 (fun y => ωS (c,c+y)) (Icc 0 H) := ws.comp (by fun_prop) hm
  have sr : ContDiffOn ℝ 4 (fun y => rS (c,c+y)) (Icc 0 H) := hsS.2.2.2.1.comp (by fun_prop) hm
  have sp : ContDiffOn ℝ 3 (fun y => φS (c,c+y)) (Icc 0 H) := hsS.2.2.2.2.1.comp (by fun_prop) hm
  have sw0 : (fun y => ωS (c,c+y)) 0=0 := by
    have hh := congrArg Real.log (hdS.2 (c,c) hcc rfl).2.2.2.2.1
    simpa only [add_zero,Real.log_exp,Real.log_one] using hh
  have rayS := bn06_cone_ray hH (GtMisc.gt19_solution_two hsS) hm
  simp only [Real.log_exp,iteratedDerivWithin_succ,iteratedDerivWithin_zero] at rayS
  have approx := bn07_cutoffApproximation hH hKC hwidth hχ hχnear hχfar cp cr cw sp sr sw
    w0 sw0 r0 norm jp jr ray rayS hρ hρH hρlim
  let pn := fun n => coneCutoffApprox χ (ρ n) φC (fun y => φS (c,c+y))
  let rn := fun n => coneCutoffApprox χ (ρ n) rC (fun y => rS (c,c+y))
  let wn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC (fun y => rS (c,c+y)) (fun y => φS (c,c+y))
  change (∀ n, ContDiffOn ℝ 3 (pn n) (Icc 0 H) ∧ ContDiffOn ℝ 4 (rn n) (Icc 0 H) ∧ wn n 0=0) ∧
    Tendsto (fun n => ckNorm 3 H (pn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (wn n-ωC)) atTop (𝓝 0) ∧ _ at approx
  obtain ⟨n0,tail⟩ := approx.2.2
  have make (n : ℕ) := march (ρ (n+n0)) (hρ _) (by linarith [hρH (n+n0)])
    (rn (n+n0)) (wn (n+n0)) (pn (n+n0))
    (approx.1 _).2.1 (tail _ (Nat.le_add_left _ _)).1 (approx.1 _).1
    (fun y hy => ⟨((tail _ (Nat.le_add_left _ _)).2.1 y hy).2.1,
      ((tail _ (Nat.le_add_left _ _)).2.1 y hy).2.2,
      ((tail _ (Nat.le_add_left _ _)).2.1 y hy).1⟩)
    (tail _ (Nat.le_add_left _ _)).2.2.1 (tail _ (Nat.le_add_left _ _)).2.2.2.1
    (tail _ (Nat.le_add_left _ _)).2.2.2.2
  choose X spec using make
  let S := fun p => (rS p,ωS p,φS p)
  have solX (n : ℕ) := (spec n).1
  have baseX (n : ℕ) : ∃ z, 0 < z ∧ z ≤ H ∧ EqOn (X n) S (Icc (c-H) c ×ˢ Icc c (c+z)) := by
    refine ⟨ρ (n+n0),hρ _,by linarith [hρH (n+n0)],?_⟩
    intro p hp
    exact Prod.ext ((spec n).2.1 p hp).1
      (Prod.ext ((spec n).2.1 p hp).2.1 ((spec n).2.1 p hp).2.2)
  have conv : Tendsto (fun n => ckNorm 3 H ((fun y => (X n (c,c+y)).2.2)-φC)+
      ckNorm 4 H ((fun y => (X n (c,c+y)).1)-rC)+
      ckNorm 3 H ((fun y => (X n (c,c+y)).2.1)-ωC)) atTop (𝓝 0) := by
    convert approx.2.1.comp (tendsto_add_atTop_nat n0) using 1
    funext n
    have ep : EqOn (fun y => (X n (c,c+y)).2.2-φC y) (pn (n+n0)-φC) (Icc 0 H) :=
      fun y hy => congrArg (fun z => z-φC y) ((spec n).2.2.1 y hy).2.2
    have er : EqOn (fun y => (X n (c,c+y)).1-rC y) (rn (n+n0)-rC) (Icc 0 H) :=
      fun y hy => congrArg (fun z => z-rC y) ((spec n).2.2.1 y hy).1
    have ew : EqOn (fun y => (X n (c,c+y)).2.1-ωC y) (wn (n+n0)-ωC) (Icc 0 H) :=
      fun y hy => congrArg (fun z => z-ωC y) ((spec n).2.2.1 y hy).2.1
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (bnc09RpLoc_ckNorm_congr (k := 3) ep)
        (bnc09RpLoc_ckNorm_congr (k := 4) er)) (bnc09RpLoc_ckNorm_congr (k := 3) ew)
  obtain ⟨solG,baseG,convG⟩ := bnc09RpLoc_approximants_restrict (n₀ := 0) hG hGH
    (fun n _ => solX n) (fun n _ => baseX n) cr cw cp conv
  have sub : Icc (0:ℝ) G ⊆ Icc 0 H := fun y hy => ⟨hy.1,hy.2.trans hGH⟩
  obtain ⟨_,_,_,r,ω,φ,_,sol,_,_,_,_,edge,cone,lo,bound,pasteR,pasteW,pasteP⟩ :=
    limit (fun n p => (X n p).1) (fun n p => (X n p).2.1) (fun n p => (X n p).2.2) rC ωC φC
      (fun n => solG n (Nat.zero_le n)) (fun n => (spec n).2.2.2)
      (by
        intro n
        obtain ⟨z,hz,hzG,eq⟩ := baseG n (Nat.zero_le n)
        exact ⟨z,hz,hzG,fun p hp => congrArg Prod.fst (eq hp),
          fun p hp => congrArg (fun z => z.2.1) (eq hp),fun p hp => congrArg (fun z => z.2.2) (eq hp)⟩)
      (cr.mono sub) (cw.mono sub) (cp.mono sub) convG
  have centre : ∀ t ∈ Icc (c-η0) (c+η0), rS (t,t)=0 ∧ partialV T rS (t,t)=1/2 ∧
      ωS (t,t)=0 ∧ φS (t,t)=a t := by
    intro t ht
    have hp : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
    have hd := hdS.2 (t,t) hp rfl
    have hw := congrArg Real.log hd.2.2.2.2.1
    simp only [Real.log_exp,Real.log_one] at hw
    exact ⟨((hdS.1 (t,t) hp).2).2 rfl,hd.1,hw,hd.2.1⟩
  have positive : ∀ p ∈ T, p.1 < p.2 → 0 < rS p := by
    intro p hp hlt
    apply lt_of_le_of_ne (hdS.1 p hp).1
    intro hz
    exact hlt.ne (((hdS.1 p hp).2).1 hz.symm)
  have data : ∀ v ∈ Icc c (c+δ), r (c,v)=rC (v-c) ∧ ω (c,v)=ωC (v-c) ∧ φ (c,v)=φC (v-c) := by
    intro v hv
    simpa only [add_sub_cancel] using cone (v-c) ⟨by linarith [hv.1],by linarith [hv.2]⟩
  let R := fun p => if p.2 ≤ c then rS p else r p
  let W := fun p => if p.2 ≤ c then ωS p else ω p
  let F := fun p => if p.2 ≤ c then φS p else φ p
  obtain ⟨solK,_,_,_,eR,eW,eF,coneK,_,posK,_⟩ := bnc09RpLoc_assemble_mixed_solution
    hδ ((hδG.trans hGH).trans hH0) hΛ hsS centre positive sol lo edge data bound pasteR pasteW pasteP
  have eExp : EqOn (fun p => Real.exp (W p)) (fun p => Real.exp (ωS p)) (centreTriangle (c-δ) c) :=
    fun p hp => congrArg Real.exp (eW hp)
  have centerK := bn07_generalCentreData hδ (hδH.trans hH0) solK hsS hdS ⟨eExp,eR,eF⟩ posK
  have coneK' : ∀ y ∈ Icc 0 δ, Real.exp (W (c,c+y))=Real.exp (ωC y) ∧ R (c,c+y)=rC y ∧ F (c,c+y)=φC y := by
    intro y hy
    have hh := coneK (c+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    simp only [add_sub_cancel_left] at hh
    exact ⟨congrArg Real.exp hh.2.1,hh.1,hh.2.2⟩
  refine ⟨(fun p => Real.exp (W p)),R,F,solK,centerK,eExp,eR,eF,coneK',?_⟩
  intro W' R' F' sol' dat' cone'
  apply bn07_uniqueness hΛ hδ sol' (GtMisc.gt19_solution_two solK) dat' centerK
  intro v hv
  have hy : v-c ∈ Icc 0 δ := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have he : c+(v-c)=v := by ring
  have h1 := cone' (v-c) hy
  have h2 := coneK' (v-c) hy
  rw [he] at h1 h2
  exact ⟨h1.1.trans h2.1.symm,h1.2.1.trans h2.2.1.symm,h1.2.2.trans h2.2.2.symm⟩

end CriticalCollapse.Prio9
