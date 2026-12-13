module

public import CriticalCollapse.Proofs.RrChainB.WeightedNull
public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps Rij276

/-- Graph node RR-63-DC2-I2, I4a (RR-63D-C2 §2.6): on the actual
truncated characteristic triangle, the cubic scalar and forcing bounds
imply both improved first jets. The proof integrates the signed mixed
radius term by its first-jet variation, including the centre/cone endpoints.
The analytic radius/weight inputs are retained explicitly in this helper. -/
theorem rr63Dc2I2_firstJetsTriangle {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE Z : ℝ × ℝ → ℝ} {Lambda eps uE C0 CF E : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE) (hLambda : Lambda ≤ 0)
    (hC0 : 0 ≤ C0) (hCF : 0 ≤ CF) (hE : 0 ≤ E)
    {p : ℝ × ℝ} (huv : p.1 < p.2) (huE : p.1 ≤ uE)
    (gap : p.2-p.1 ≤ 4*r p)
    (hsub : deltaTriangle uE p ⊆ D)
    (hpi : ∀ q ∈ deltaTriangle uE p, q ∈ closure (interior D))
    (hgeom : ∀ q ∈ deltaTriangle uE p,
      0 ≤ r q ∧ r q ≤ r p ∧ r q/3 ≤ rE q ∧
      1/4 ≤ partialV D rE q ∧ partialV D rE q ≤ 3/4 ∧
      1/4 ≤ -partialU D rE q ∧ -partialU D rE q ≤ 3/4)
    (hrpos : ∀ q ∈ deltaTriangle uE p, q.1 < q.2 → 0 < r q)
    (hZ : ∀ q ∈ deltaTriangle uE p, 0 ≤ Z q ∧ Z q ≤ Z p)
    (hcentre : ∀ s, (s,s) ∈ deltaTriangle uE p → rE (s,s) = 0)
    (hcone : ∀ v, (uE,v) ∈ deltaTriangle uE p →
      scalarDifference phi phiE eps (uE,v) = 0 ∧
      partialV D (scalarDifference phi phiE eps) (uE,v) = 0)
    (hscalar : ∀ q ∈ deltaTriangle uE p,
      |scalarDifference phi phiE eps q| ≤ C0*E*(r q)^3*Z q)
    (hforcing : ∀ q ∈ deltaTriangle uE p,
      |scalarDifferenceForcing D r rE phi eps q| ≤ CF*E*(r q)^2*Z q) :
    |partialV D (scalarDifference phi phiE eps) p| ≤ (8*CF+20*C0)*E*(r p)^2*Z p ∧
    |partialU D (scalarDifference phi phiE eps) p| ≤ (8*CF+20*C0)*E*(r p)^2*Z p := by
  let f := scalarDifference phi phiE eps
  let W := fun q => Real.sqrt (rE q)*f q
  let T := partialU D (partialV D rE)
  let b := min p.2 uE
  have hD := he.2.1
  have hr3 : ContDiffOn ℝ 3 rE D := he.2.2.2.1.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 f D := he.2.2.2.2.1.sub (contDiffOn_const.mul hs.2.2.2.2.1)
  have hr2 : ContDiffOn ℝ 2 rE D := hr3.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f D := hf3.of_le (by norm_num)
  have hrv2 := contDiffOn_partialV (n := 2) hr3 hD
  have hru2 := contDiffOn_partialU (n := 2) hr3 hD
  have hfv2 := contDiffOn_partialV (n := 2) hf3 hD
  have hfu2 := contDiffOn_partialU (n := 2) hf3 hD
  have hT1 : ContDiffOn ℝ 1 T D := contDiffOn_partialU (n := 1) hrv2 hD
  have hself : p ∈ deltaTriangle uE p := ⟨le_rfl,huE,huv.le,le_rfl⟩
  have hRp : 0 < r p := hrpos p hself huv
  have hZp : 0 ≤ Z p := (hZ p hself).1
  have hpb : p.1 ≤ b := le_min huv.le huE
  have hqbound (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |partialV D rE q| ≤ 1 ∧ |partialU D rE q| ≤ 1 := by
    obtain ⟨_r,_R,_comp,p0,p1,q0,q1⟩ := hgeom q hq
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have hrEnonneg (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) : 0 ≤ rE q :=
    (div_nonneg (hgeom q hq).1 (by norm_num : (0 : ℝ) ≤ 3)).trans (hgeom q hq).2.2.1
  have hrEpos (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) (hlt : q.1 < q.2) : 0 < rE q :=
    (div_pos (hrpos q hq hlt) (by norm_num : (0 : ℝ) < 3)).trans_le (hgeom q hq).2.2.1
  have hz (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) (hr0 : rE q = 0) : f q = 0 := by
    have hr0' : r q = 0 := by linarith only [(hgeom q hq).1,(hgeom q hq).2.2.1,hr0]
    have H := hscalar q hq
    have H0 : |f q| ≤ 0 := by
      simpa only [hr0',zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul] using H
    exact abs_eq_zero.mp (le_antisymm H0 (abs_nonneg _))
  have eV (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      partialV D W q = Real.sqrt (rE q)*partialV D f q+
        partialV D rE q*f q/(2*Real.sqrt (rE q)) :=
    sqrtProduct_partialV hD (hr3.of_le (by norm_num)) (hf3.of_le (by norm_num)) (hsub hq) (hz q hq)
  have eU (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      partialU D W q = Real.sqrt (rE q)*partialU D f q+
        partialU D rE q*f q/(2*Real.sqrt (rE q)) :=
    sqrtProduct_partialU hD (hr3.of_le (by norm_num)) (hf3.of_le (by norm_num)) (hsub hq) (hz q hq)
  have hTneg (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) : T q ≤ 0 := by
    have hw := (he.2.2.2.2.2.2 q (hsub hq)).2.1
    have hm : Lambda*OE q*rE q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hLambda (he.2.2.2.2.2.1 q (hsub hq)).le) (hrEnonneg q hq)
    dsimp only [T]
    linarith only [hw,hm]
  have hTraceU {g : ℝ × ℝ → ℝ} {a b v t : ℝ}
      (hseg : ∀ s ∈ Icc a b, (s,v) ∈ D) (ht : t ∈ Ioo a b)
      (hd : DifferentiableWithinAt ℝ g D (t,v)) :
      HasDerivAt (fun s => g (s,v)) (partialU D g (t,v)) t := by
    have hl := (hasDerivWithinAt_id t (Icc a b)).prodMk
      (hasDerivWithinAt_const t (Icc a b) v)
    exact (hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hseg).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hTraceV {g : ℝ × ℝ → ℝ} {a b u t : ℝ}
      (hseg : ∀ s ∈ Icc a b, (u,s) ∈ D) (ht : t ∈ Ioo a b)
      (hd : DifferentiableWithinAt ℝ g D (u,t)) :
      HasDerivAt (fun s => g (u,s)) (partialV D g (u,t)) t := by
    have hl := (hasDerivWithinAt_const t (Icc a b) u).prodMk
      (hasDerivWithinAt_id t (Icc a b))
    exact (hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hseg).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have segU (s : ℝ) (hs' : s ∈ Icc p.1 b) : (s,p.2) ∈ deltaTriangle uE p :=
    ⟨hs'.1,hs'.2.trans (min_le_right _ _),hs'.2.trans (min_le_left _ _),le_rfl⟩
  have segV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ deltaTriangle uE p :=
    ⟨le_rfl,huE,ht.1,ht.2⟩
  have geomU (s : ℝ) (hs' : s ∈ Icc p.1 b) := hgeom (s,p.2) (segU s hs')
  have geomV (t : ℝ) (ht : t ∈ Icc p.1 p.2) := hgeom (p.1,t) (segV t ht)
  have cv := rr63Dc2I2_weightedTraceContinuous hRp.le hZp hC0 hE
    (hr3.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (hf3.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (hrv2.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (hfv2.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (fun s hs' => ⟨(geomU s hs').1,(geomU s hs').2.1,(geomU s hs').2.2.1,
      (hZ _ (segU s hs')).1,(hZ _ (segU s hs')).2,(hqbound _ (segU s hs')).1⟩)
    (fun s hs' => hscalar _ (segU s hs'))
  have cu := rr63Dc2I2_weightedTraceContinuous hRp.le hZp hC0 hE
    (hr3.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (hf3.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (hru2.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (hfu2.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (fun t ht => ⟨(geomV t ht).1,(geomV t ht).2.1,(geomV t ht).2.2.1,
      (hZ _ (segV t ht)).1,(hZ _ (segV t ht)).2,(hqbound _ (segV t ht)).2⟩)
    (fun t ht => hscalar _ (segV t ht))
  have hcv : ContinuousOn (fun s => partialV D W (s,p.2)) (Icc p.1 b) :=
    cv.congr (fun s hs' => eV _ (segU s hs'))
  have hcu : ContinuousOn (fun t => partialU D W (p.1,t)) (Icc p.1 p.2) :=
    cu.congr (fun t ht => eU _ (segV t ht))
  have zeroV : partialV D W (b,p.2) = 0 := by
    rw [eV _ (segU b ⟨hpb,le_rfl⟩)]
    by_cases hle : p.2 ≤ uE
    · have hb : b = p.2 := min_eq_left hle
      rw [hb,hcentre p.2 (by simpa only [hb] using segU b ⟨hpb,le_rfl⟩)]
      simp
    · have hb : b = uE := min_eq_right (not_le.mp hle).le
      have hz0 := hcone p.2 (by simpa only [hb] using segU b ⟨hpb,le_rfl⟩)
      change f (uE,p.2) = 0 ∧ partialV D f (uE,p.2) = 0 at hz0
      rw [hb,hz0.1,hz0.2]
      simp
  have zeroU : partialU D W (p.1,p.1) = 0 := by
    rw [eU _ (segV p.1 ⟨le_rfl,huv.le⟩),hcentre p.1 (segV p.1 ⟨le_rfl,huv.le⟩)]
    simp
  have hvarV : partialV D rE (p.1,p.2)-partialV D rE (b,p.2) ≤ 1 := by
    linarith only [(geomU p.1 ⟨le_rfl,hpb⟩).2.2.2.2.1,
      (geomU b ⟨hpb,le_rfl⟩).2.2.2.1]
  have hvarU : partialU D rE (p.1,p.1)-partialU D rE (p.1,p.2) ≤ 1 := by
    linarith only [(geomV p.1 ⟨le_rfl,huv.le⟩).2.2.2.2.2.1,
      (geomV p.2 ⟨huv.le,le_rfl⟩).2.2.2.2.2.2]
  have hWV := rr63Dc2I2_weightedNullBound hpb
    (show b-p.1 ≤ 4*r p by linarith only [gap,min_le_left p.2 uE]) hRp.le hZp hC0 hCF hE
    hcv (hrv2.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (hT1.continuousOn.comp (by fun_prop) (fun s hs' => hsub (segU s hs')))
    (fun s hs' => hTraceU (fun t ht => hsub (segU t ht)) hs'
      (sqrtProduct_partials_differentiable hD hr2 hf2
        (hsub (segU s ⟨hs'.1.le,hs'.2.le⟩))
        (hrEpos _ (segU s ⟨hs'.1.le,hs'.2.le⟩)
          (hs'.2.trans_le (min_le_left _ _)))).2)
    (fun s hs' => hTraceU (fun t ht => hsub (segU t ht)) hs'
      (hrv2.differentiableOn (by norm_num) _ (hsub (segU s ⟨hs'.1.le,hs'.2.le⟩))))
    hvarV
    (fun s hs' => ⟨hrpos _ (segU s ⟨hs'.1.le,hs'.2.le⟩) (hs'.2.trans_le (min_le_left _ _)),
      (geomU s ⟨hs'.1.le,hs'.2.le⟩).2.1,(geomU s ⟨hs'.1.le,hs'.2.le⟩).2.2.1,
      (hZ _ (segU s ⟨hs'.1.le,hs'.2.le⟩)).1,(hZ _ (segU s ⟨hs'.1.le,hs'.2.le⟩)).2,
      hTneg _ (segU s ⟨hs'.1.le,hs'.2.le⟩),
      (hqbound _ (segU s ⟨hs'.1.le,hs'.2.le⟩)).1,(hqbound _ (segU s ⟨hs'.1.le,hs'.2.le⟩)).2⟩)
    (fun s hs' => hscalar _ (segU s ⟨hs'.1.le,hs'.2.le⟩))
    (fun s hs' => hforcing _ (segU s ⟨hs'.1.le,hs'.2.le⟩))
    (fun s hs' => rr63Dc2I2_weightedRadiusEquation hs he
      (hsub (segU s ⟨hs'.1.le,hs'.2.le⟩))
      (hrEpos _ (segU s ⟨hs'.1.le,hs'.2.le⟩) (hs'.2.trans_le (min_le_left _ _))))
  have outComm (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
      partialV D (partialU D W) (p.1,t) = partialU D (partialV D W) (p.1,t) := by
    have hq := segV t ⟨ht.1.le,ht.2.le⟩
    exact (partialUV_comm_withinAt hD (hsub hq)
      (((hr2 _ (hsub hq)).sqrt (hrEpos _ hq ht.1).ne').mul (hf2 _ (hsub hq)))
      (hpi _ hq)).symm
  have hWU := rr63Dc2I2_weightedNullBound huv.le gap hRp.le hZp hC0 hCF hE
    hcu (hru2.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (hT1.continuousOn.comp (by fun_prop) (fun t ht => hsub (segV t ht)))
    (fun t ht => hTraceV (fun s hs' => hsub (segV s hs')) ht
      (sqrtProduct_partials_differentiable hD hr2 hf2 (hsub (segV t ⟨ht.1.le,ht.2.le⟩))
        (hrEpos _ (segV t ⟨ht.1.le,ht.2.le⟩) ht.1)).1)
    (fun t ht => by
      have H := hTraceV (fun s hs' => hsub (segV s hs')) ht
        (hru2.differentiableOn (by norm_num) _ (hsub (segV t ⟨ht.1.le,ht.2.le⟩)))
      rwa [← partialU_partialV_comm hr2 hD (hsub (segV t ⟨ht.1.le,ht.2.le⟩))
        (hpi _ (segV t ⟨ht.1.le,ht.2.le⟩))] at H)
    hvarU
    (fun t ht => ⟨hrpos _ (segV t ⟨ht.1.le,ht.2.le⟩) ht.1,
      (geomV t ⟨ht.1.le,ht.2.le⟩).2.1,(geomV t ⟨ht.1.le,ht.2.le⟩).2.2.1,
      (hZ _ (segV t ⟨ht.1.le,ht.2.le⟩)).1,(hZ _ (segV t ⟨ht.1.le,ht.2.le⟩)).2,
      hTneg _ (segV t ⟨ht.1.le,ht.2.le⟩),
      (hqbound _ (segV t ⟨ht.1.le,ht.2.le⟩)).1,(hqbound _ (segV t ⟨ht.1.le,ht.2.le⟩)).2⟩)
    (fun t ht => hscalar _ (segV t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => hforcing _ (segV t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => by
      rw [outComm t ht]
      exact rr63Dc2I2_weightedRadiusEquation hs he (hsub (segV t ⟨ht.1.le,ht.2.le⟩))
        (hrEpos _ (segV t ⟨ht.1.le,ht.2.le⟩) ht.1))
  have wv : |partialV D W p| ≤ (4*CF+9*C0)*E*(r p)^2*Real.sqrt (r p)*Z p := by
    simpa only [zeroV,zero_sub,abs_neg] using hWV
  have wu : |partialU D W p| ≤ (4*CF+9*C0)*E*(r p)^2*Real.sqrt (r p)*Z p := by
    simpa only [zeroU,sub_zero] using hWU
  have hv := rr63Dc2I2_firstJetFromWeighted hRp (hgeom p hself).2.2.1 hC0
    (by positivity : 0 ≤ 4*CF+9*C0) hE hZp (hqbound p hself).1 (hscalar p hself) (eV p hself) wv
  have hu := rr63Dc2I2_firstJetFromWeighted hRp (hgeom p hself).2.2.1 hC0
    (by positivity : 0 ≤ 4*CF+9*C0) hE hZp (hqbound p hself).2 (hscalar p hself) (eU p hself) wu
  constructor
  · convert hv using 1
    ring
  · convert hu using 1
    ring

end CriticalCollapse.RrChainB
