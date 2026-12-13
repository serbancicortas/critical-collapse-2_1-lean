module

public import CriticalCollapse.Proofs.B03265.CornerRectRadius
public import CriticalCollapse.Proofs.B03265.CornerSecondTransport

@[expose] public section
namespace CriticalCollapse.B03265
open Set Filter Topology MeasureTheory Ode4 Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, actual AXC2b integral rows: a frozen C² solution
satisfies the M,Q1 and triangular P1 formulas on the closed rectangle,
including both corner-reaching axes, with all jets computed within it. -/
theorem bnc0903_actual_rectangle_second_integrals {Λ c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (R : AxcK3Verified.Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y \ {(c,c)}) :
    let D := cornerNullRectangle c x y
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
  let D := cornerNullRectangle c x y
  let U := partialU D
  let V := partialV D
  let T := U (V φ)
  let F2 := fun q => -U r q*V (V φ) q+axc2bL2 D r φ q
  let FQ := fun q => -3*V r q*T q+axc2bL2 D r φ q
  let FP := fun q => -3*U r q*T q+axc2bL1 D r φ q
  obtain ⟨_,hD,_,hr,hφ,_,heq⟩ := hX
  have hr2 : ContDiffOn ℝ 2 r (cornerNullRectangle c x y) := hr.of_le (by norm_num)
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
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  have hBounds := bnc0903_rectangle_radius_bounds hx hy hr1 R hR
  have hpos (q : ℝ × ℝ) (hq : q ∈ D \ {(c,c)}) : 0 < r q :=
    (bnc0903_rectangle_radius_positive hx hy hr1 R hR q hq.1).2 hq.2
  have hleft : Ico (c-x) c ×ˢ Icc c (c+y) ⊆ D \ {(c,c)} := by
    intro q hq
    refine ⟨⟨⟨hq.1.1,hq.1.2.le⟩,hq.2⟩,?_⟩
    intro he
    exact hq.1.2.ne (congrArg Prod.fst he)
  have htop : Icc (c-x) c ×ˢ Ioc c (c+y) ⊆ D \ {(c,c)} := by
    intro q hq
    refine ⟨⟨hq.1,⟨hq.2.1.le,hq.2.2⟩⟩,?_⟩
    intro he
    exact hq.2.1.ne' (congrArg Prod.snd he)
  have hIn : (Ico (c-x) c).Nontrivial :=
    ⟨c-x,⟨le_rfl,by linarith⟩,c-x/2,⟨by linarith,by linarith⟩,by linarith⟩
  have hJn : (Ioc c (c+y)).Nontrivial :=
    ⟨c+y/2,⟨by linarith,by linarith⟩,c+y,⟨by linarith,le_rfl⟩,by linarith⟩
  have hIc : (Icc (c-x) c).Nontrivial :=
    ⟨c-x,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
  have hJc : (Icc c (c+y)).Nontrivial :=
    ⟨c,⟨le_rfl,by linarith⟩,c+y,⟨by linarith,le_rfl⟩,by linarith⟩
  have trV (u : ℝ) (hu : u ∈ Icc (c-x) c)
      (v : ℝ) (hv : v ∈ Ioo c (c+y)) :=
    bnc0903_second_equations_on_patch ordConnected_Icc ordConnected_Ioc hIc hJn hD
      (fun q hq => (htop hq).1) hr2 hφ
      (fun q hq => hpos q (htop hq)) hWave
      (p := (u,v)) ⟨hu,⟨hv.1,hv.2.le⟩⟩
  have trU (v : ℝ) (hv : v ∈ Icc c (c+y))
      (u : ℝ) (hu : u ∈ Ioo (c-x) c) :=
    bnc0903_second_equations_on_patch ordConnected_Ico ordConnected_Icc hIn hJc hD
      (fun q hq => (hleft hq).1) hr2 hφ
      (fun q hq => hpos q (hleft hq)) hWave
      (p := (u,v)) ⟨⟨hu.1.le,hu.2⟩,hv⟩
  have rowV (a : ℝ) (ha : 0 < a) (T0 F : ℝ × ℝ → ℝ)
      (cT0 : ContinuousOn T0 D) (cF : ContinuousOn F D)
      (hd : ∀ u ∈ Icc (c-x) c, ∀ v ∈ Ioo c (c+y),
        HasDerivAt (fun s => (r (u,s))^a*T0 (u,s))
          ((r (u,v))^(a-1)*F (u,v)/2) v) :
      (r p)^a*T0 p=(r (p.1,c))^a*T0 (p.1,c)+
        ∫ v in c..p.2, (r (p.1,v))^(a-1)*F (p.1,v)/2 := by
    have hm : MapsTo (fun v => (p.1,v)) (Icc c p.2) D :=
      fun v hv => ⟨hp.1.1,⟨hv.1,hv.2.trans hp.1.2.2⟩⟩
    have hs : Ioo c p.2 ⊆ Ioo c (c+y) := fun v hv => ⟨hv.1,hv.2.trans_le hp.1.2.2⟩
    exact bnc0903_weighted_FTC hp.1.2.1 ha (show (0:ℝ)<973/2000 by norm_num)
      (hr2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (cT0.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (cF.comp (continuous_const.prodMk continuous_id).continuousOn hm)
      (fun v hv => (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1.1
        (hr2.differentiableOn (by norm_num) _ (hm (Ioo_subset_Icc_self hv)))).hasDerivAt
        (Icc_mem_nhds (hs hv).1 (hs hv).2))
      (fun v hv => hpos (p.1,v) (htop ⟨hp.1.1,⟨hv.1,hv.2.le.trans hp.1.2.2⟩⟩))
      (Or.inl (fun v hv => (hBounds (p.1,v) (hm (Ioo_subset_Icc_self hv))).2.1.1))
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
  have hs : Ioo p.1 c ⊆ Ioo (c-x) c := fun u hu => ⟨hp.1.1.1.trans_lt hu.1,hu.2⟩
  have rowQ := bnc0903_weighted_FTC hp.1.1.2 (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<973/2000 by norm_num)
    (hr2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (cQ.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (cFQ.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (fun u hu => (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.1.2
      (hr2.differentiableOn (by norm_num) _ (hm (Ioo_subset_Icc_self hu)))).hasDerivAt
      (Icc_mem_nhds (hs hu).1 (hs hu).2))
    (fun u hu => hpos (u,p.2) (hleft ⟨⟨hp.1.1.1.trans hu.1.le,hu.2⟩,hp.1.2⟩))
    (Or.inr (fun u hu => by
      have h := (hBounds (u,p.2) (hm (Ioo_subset_Icc_self hu))).1.1
      change (973/2000:ℝ) ≤ -partialU (Icc (c-x) c ×ˢ Icc c (c+y)) r (u,p.2) at h
      linarith only [h]))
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
