module

public import CriticalCollapse.Proofs.Defs146.Axc2bIntegralRows
public import CriticalCollapse.Proofs.Defs146.Axc2bTransport
public import CriticalCollapse.Proofs.B03265.CornerWave

@[expose] public section
namespace CriticalCollapse.B03265
open Set Filter Topology MeasureTheory Ode4 Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, order-two rows: the actual closed-domain second
jets satisfy all three weighted equations on every positive-radius
product patch. Positivity is required only on that patch. -/
theorem bnc0903_second_equations_on_patch {I J : Set ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ D) (hsub : I ×ˢ J ⊆ D)
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    HasDerivWithinAt (fun v => (r (p.1,v))^(3/2:ℝ)*M (p.1,v))
      ((r p)^(1/2:ℝ)*(-U r p*V (V φ) p + axc2bL2 D r φ p)/2) J p.2 ∧
    HasDerivWithinAt (fun u => (r (u,p.2))^(1/2:ℝ)*V (V φ) (u,p.2))
      ((r p)^(-(1/2):ℝ)*(-3*V r p*M p + axc2bL2 D r φ p)/2) I p.1 ∧
    HasDerivWithinAt (fun v => (r (p.1,v))^(1/2:ℝ)*U (U φ) (p.1,v))
      ((r p)^(-(1/2):ℝ)*(-3*U r p*M p + axc2bL1 D r φ p)/2) J p.2 := by
  have hS := (bn08_rectangle_calculus hI hJ hIn hJn).1
  have h1r := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num))
  have h1φ := bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
  have h2r := bnc0904_second_subset hsub hS hD hr
  have h2φ := bnc0904_second_subset hsub hS hD hφ
  have eU (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialU E f = jetPartial E (1,0) f := rfl
  have eV (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialV E f = jetPartial E (0,1) f := rfl
  have eL1 : EqOn (axc2bL1 (I ×ˢ J) r φ) (axc2bL1 D r φ) (I ×ˢ J) := by
    intro q hq
    simp only [axc2bL1,eU,eV,h2r (1,0) (1,0) hq,h2r (1,0) (0,1) hq,
      h1φ (0,1) hq,h1φ (1,0) hq]
  have eL2 : EqOn (axc2bL2 (I ×ˢ J) r φ) (axc2bL2 D r φ) (I ×ˢ J) := by
    intro q hq
    simp only [axc2bL2,eU,eV,h2r (0,1) (1,0) hq,h2r (0,1) (0,1) hq,
      h1φ (0,1) hq,h1φ (1,0) hq]
  have hWS : ∀ q ∈ (I ×ˢ J), 2*r q*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) q +
      partialU (I ×ˢ J) r q*partialV (I ×ˢ J) φ q + partialV (I ×ˢ J) r q*partialU (I ×ˢ J) φ q = 0 := by
    intro q hq
    simp only [eU,eV,h2φ (1,0) (0,1) hq,h1r (1,0) hq,h1r (0,1) hq,
      h1φ (0,1) hq,h1φ (1,0) hq]
    exact hWave q (hsub hq)
  obtain ⟨hc,hd,he⟩ := gtCtAxc2b_equations hI hJ hIn hJn (hr.mono hsub)
    (hφ.mono hsub) hrpos hWS hp
  dsimp only at hc hd he ⊢
  simp only [eU,eV,h1r (1,0) hp,h1r (0,1) hp,h2φ (0,1) (0,1) hp,
    h2φ (1,0) (0,1) hp,eL1 hp,eL2 hp] at hc hd he
  refine ⟨hc.congr ?_ ?_,hd.congr ?_ ?_,he.congr ?_ ?_⟩
  · intro v hv
    simp only [eU,eV,h2φ (1,0) (0,1) (x := (p.1,v)) ⟨hp.1,hv⟩]
  · simp only [eU,eV,h2φ (1,0) (0,1) hp]
  · intro u hu
    simp only [eV,h2φ (0,1) (0,1) (x := (u,p.2)) ⟨hu,hp.2⟩]
  · simp only [eV,h2φ (0,1) (0,1) hp]
  · intro v hv
    simp only [eU,h2φ (1,0) (1,0) (x := (p.1,v)) ⟨hp.1,hv⟩]
  · simp only [eU,h2φ (1,0) (1,0) hp]


/-- Graph node BNC09-03, order-two endpoint step:
weighted transport reaches a closed endpoint where the radius vanishes.
Only classical continuity on the interval is used at the endpoint. -/
theorem bnc0903_weighted_FTC {l h a m : ℝ} (hlh : l ≤ h)
    (ha : 0 < a) (hm : 0 < m) {R T dR F : ℝ → ℝ}
    (hR : ContinuousOn R (Icc l h)) (hT : ContinuousOn T (Icc l h))
    (hF : ContinuousOn F (Icc l h))
    (hdR : ∀ t ∈ Ioo l h, HasDerivAt R (dR t) t)
    (hpos : ∀ t ∈ Ioo l h, 0 < R t)
    (hsign : (∀ t ∈ Ioo l h, m ≤ dR t) ∨ (∀ t ∈ Ioo l h, dR t ≤ -m))
    (hd : ∀ t ∈ Ioo l h, HasDerivAt (fun s => (R s)^a*T s)
      ((R t)^(a-1)*F t/2) t) :
    (R h)^a*T h = (R l)^a*T l + ∫ t in l..h, (R t)^(a-1)*F t/2 := by
  have hc := (hR.rpow_const (fun _ _ => Or.inr ha.le)).mul hT
  have hi := bnc0904_endpoint_integrable hlh ha hm hR hF hdR hpos hsign
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlh hc hd hi
  change (∫ t in l..h, (R t)^(a-1)*F t/2) = (R h)^a*T h-(R l)^a*T l at he
  linarith

/-- Graph node BNC09-03, actual AXC2b integral rows: a frozen C² solution
satisfies the M,Q1 and triangular P1 formulas on the closed quadrant,
including both corner-reaching axes, with all jets computed within it. -/
theorem bnc0903_actual_second_integrals {Λ c η m M : ℝ} (hη : 0 < η)
    {Ω2 r φ : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hX : IsDoubleNullSolution 2 Λ (bncQuadrant c η) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant c η) :
    let D := bncQuadrant c η
    let U := partialU D
    let V := partialV D
    let T := U (V φ)
    ((r p)^(3/2:ℝ)*T p = (r (p.1,c))^(3/2:ℝ)*T (p.1,c) +
      ∫ v in c..p.2, (r (p.1,v))^(1/2:ℝ)*
        (-U r (p.1,v)*V (V φ) (p.1,v)+axc2bL2 D r φ (p.1,v))/2) ∧
    ((r p)^(1/2:ℝ)*V (V φ) p = (r (c,p.2))^(1/2:ℝ)*V (V φ) (c,p.2) +
      ∫ u in p.1..c, (r (u,p.2))^(-(1/2):ℝ)*
        (3*V r (u,p.2)*T (u,p.2)-axc2bL2 D r φ (u,p.2))/2) ∧
    ((r p)^(1/2:ℝ)*U (U φ) p = (r (p.1,c))^(1/2:ℝ)*U (U φ) (p.1,c) +
      ∫ v in c..p.2, (r (p.1,v))^(-(1/2):ℝ)*
        (-3*U r (p.1,v)*T (p.1,v)+axc2bL1 D r φ (p.1,v))/2) := by
  let D := bncQuadrant c η
  let U := partialU D
  let V := partialV D
  let T := U (V φ)
  let F2 := fun q => -U r q*V (V φ) q+axc2bL2 D r φ q
  let FQ := fun q => -3*V r q*T q+axc2bL2 D r φ q
  let FP := fun q => -3*U r q*T q+axc2bL1 D r φ q
  obtain ⟨_,hD,_,hr,hφ,_,heq⟩ := hX
  have hr2 : ContDiffOn ℝ 2 r (bncQuadrant c η) := hr.of_le (by norm_num)
  have hWave : ∀ q ∈ D, 2*r q*U (V φ) q+U r q*V φ q+V r q*U φ q=0 := by
    intro q hq
    have he := (heq q hq).1
    dsimp only [D,U,V]
    linarith
  obtain ⟨s1,s2,cT,cQ,cP⟩ := gtCtAxc2b_sources_continuous hD hr2 hφ
  have cUr := (Calc.contDiffOn_partialU hD hr2).continuousOn
  have cVr := (Calc.contDiffOn_partialV hD hr2).continuousOn
  have cF2 : ContinuousOn F2 D := (cUr.neg.mul cQ).add s2
  have cFQ : ContinuousOn FQ D := ((cVr.const_mul (-3)).mul cT).add s2
  have cFP : ContinuousOn FP D := ((cUr.const_mul (-3)).mul cT).add s1
  obtain ⟨hleft,htop,hIn,hJn,hIc,hJc⟩ := bnc0904_punctured_patches (uEdge := c) hη
  have trV (u : ℝ) (hu : u ∈ Icc (c-η) c)
      (v : ℝ) (hv : v ∈ Ioo c (c+η)) :=
    bnc0903_second_equations_on_patch ordConnected_Icc ordConnected_Ioc hIc hJn hD
      (fun q hq => (htop hq).1) hr2 hφ
      (fun q hq => bnc0904_radius_positive g (htop hq)) hWave
      (p := (u,v)) ⟨hu,⟨hv.1,hv.2.le⟩⟩
  have trU (v : ℝ) (hv : v ∈ Icc c (c+η))
      (u : ℝ) (hu : u ∈ Ioo (c-η) c) :=
    bnc0903_second_equations_on_patch ordConnected_Ico ordConnected_Icc hIn hJc hD
      (fun q hq => (hleft hq).1) hr2 hφ
      (fun q hq => bnc0904_radius_positive g (hleft hq)) hWave
      (p := (u,v)) ⟨⟨hu.1.le,hu.2⟩,hv⟩
  have rowV (a : ℝ) (ha : 0 < a) (T0 F : ℝ × ℝ → ℝ)
      (cT0 : ContinuousOn T0 D) (cF : ContinuousOn F D)
      (hd : ∀ u ∈ Icc (c-η) c, ∀ v ∈ Ioo c (c+η),
        HasDerivAt (fun s => (r (u,s))^a*T0 (u,s))
          ((r (u,v))^(a-1)*F (u,v)/2) v) :
      (r p)^a*T0 p=(r (p.1,c))^a*T0 (p.1,c)+
        ∫ v in c..p.2, (r (p.1,v))^(a-1)*F (p.1,v)/2 := by
    have hm : MapsTo (fun v => (p.1,v)) (Icc c p.2) D :=
      fun v hv => ⟨hp.1.1,⟨hv.1,hv.2.trans hp.1.2.2⟩⟩
    have hs : Ioo c p.2 ⊆ Ioo c (c+η) := fun v hv => ⟨hv.1,hv.2.trans_le hp.1.2.2⟩
    exact bnc0903_weighted_FTC hp.1.2.1 ha g.lower_pos
      (g.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (cT0.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (cF.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (fun v hv => (bnc0904_radius_sliceV g hp.1.1 (hm (Ioo_subset_Icc_self hv)).2).hasDerivAt
        (Icc_mem_nhds (hs hv).1 (hs hv).2))
      (fun v hv => bnc0904_radius_positive g (htop ⟨hp.1.1,⟨hv.1,hv.2.le.trans hp.1.2.2⟩⟩))
      (Or.inl (fun v hv => (g.slopes (p.1,v) (hm (Ioo_subset_Icc_self hv))).2.2.1))
      (fun v hv => hd p.1 hp.1.1 v (hs hv))
  have row2 := rowV (3/2) (by norm_num) T F2 cT cF2 (by
    intro u hu v hv
    convert (trV u hu v hv).1.hasDerivAt (Ioc_mem_nhds hv.1 hv.2) using 1
    norm_num [T,F2,D,U,V])
  have rowP := rowV (1/2) (by norm_num) (U (U φ)) FP cP cFP (by
    intro u hu v hv
    convert (trV u hu v hv).2.2.hasDerivAt (Ioc_mem_nhds hv.1 hv.2) using 1
    norm_num [T,FP,D,U,V])
  have hm : MapsTo (fun u => (u,p.2)) (Icc p.1 c) D :=
    fun u hu => ⟨⟨hp.1.1.1.trans hu.1,hu.2⟩,hp.1.2⟩
  have hs : Ioo p.1 c ⊆ Ioo (c-η) c := fun u hu => ⟨hp.1.1.1.trans_lt hu.1,hu.2⟩
  have rowQ := bnc0903_weighted_FTC hp.1.1.2 (show (0:ℝ)<1/2 by norm_num) g.lower_pos
    (g.regular.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (cQ.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (cFQ.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (fun u hu => (bnc0904_radius_sliceU g (hm (Ioo_subset_Icc_self hu)).1 hp.1.2).hasDerivAt
      (Icc_mem_nhds (hs hu).1 (hs hu).2))
    (fun u hu => bnc0904_radius_positive g (hleft ⟨⟨hp.1.1.1.trans hu.1.le,hu.2⟩,hp.1.2⟩))
    (Or.inr (fun u hu => by have h := (g.slopes (u,p.2) (hm (Ioo_subset_Icc_self hu))).1; linarith))
    (by
      intro u hu
      convert (trU p.2 hp.1.2 u (hs hu)).2.1.hasDerivAt
        (Ico_mem_nhds (hs hu).1 hu.2) using 1 <;> norm_num [T,FQ,D,U,V])
  norm_num only [show (3/2:ℝ)-1=1/2 by norm_num] at row2
  norm_num only [show (1/2:ℝ)-1= -(1/2) by norm_num] at rowP rowQ
  refine ⟨row2,?_,rowP⟩
  have hneg : (∫ u in p.1..c, (r (u,p.2))^(-(1/2):ℝ)*FQ (u,p.2)/2) =
      -(∫ u in p.1..c, (r (u,p.2))^(-(1/2):ℝ)*
        (3*V r (u,p.2)*T (u,p.2)-axc2bL2 D r φ (u,p.2))/2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext u
    dsimp [FQ]
    ring
  simp only [Function.comp_apply,id_eq] at rowQ
  rw [hneg] at rowQ
  linarith

end CriticalCollapse.B03265
