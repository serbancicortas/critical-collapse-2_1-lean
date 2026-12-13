module

public import CriticalCollapse.Proofs.SideS3.S0Time

/-! # A local moving-interval rule for GT-CT-S0
Source: L.253–258.
The rule only asks for a rectangle around the integration segment, avoiding any
assumption about a kernel outside its analytic domain.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.253–258): local Leibniz rule on a closed rectangle.
Only the parameter derivative is required; no derivative in the integration variable is used. -/
lemma hasDerivAt_movingIntegral_local {F F' : ℝ → ℝ → ℝ} {a b c d x : ℝ}
    (hx : a < x ∧ x < b) (hcd : c ≤ d)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hc' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc c d))
    (hd : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d,
      HasDerivWithinAt (fun r => F r s) (F' r s) (Icc a b) r)
    {lo hi : ℝ → ℝ} {lo' hi' : ℝ}
    (hlo : HasDerivAt lo lo' x) (hhi : HasDerivAt hi hi' x)
    (hlo_mem : lo x ∈ Ioo c d) (hhi_mem : hi x ∈ Ioo c d) :
    HasDerivAt (fun r => ∫ s in lo r..hi r, F r s)
      ((∫ s in lo x..hi x, F' x s)+F x (hi x)*hi'-F x (lo x)*lo') x := by
  have hab : a ≤ b := hx.1.le.trans hx.2.le
  let cr : ℝ → ℝ := fun r => max a (min r b)
  let cs : ℝ → ℝ := fun s => max c (min s d)
  have hcr : Continuous cr := continuous_const.max (continuous_id.min continuous_const)
  have hcs : Continuous cs := continuous_const.max (continuous_id.min continuous_const)
  have hcrm : ∀ r, cr r ∈ Icc a b := fun r => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hcsm : ∀ s, cs s ∈ Icc c d := fun s => ⟨le_max_left _ _,max_le hcd (min_le_right _ _)⟩
  have hcre : ∀ r ∈ Icc a b, cr r = r := fun r hr => by
    simp only [cr,min_eq_left hr.2,max_eq_right hr.1]
  have hcse : ∀ s ∈ Icc c d, cs s = s := fun s hs => by
    simp only [cs,min_eq_left hs.2,max_eq_right hs.1]
  let E : ℝ → ℝ → ℝ := fun r s => arctanExt (fun r => F r (cs s)) (fun r => F' r (cs s)) a b r
  let E' : ℝ → ℝ → ℝ := fun r s => F' (cr r) (cs s)*(1/(1+(r-cr r)^2))
  have hFc : Continuous (fun q : ℝ × ℝ => F (cr q.1) (cs q.2)) :=
    hc.comp_continuous ((hcr.comp continuous_fst).prodMk (hcs.comp continuous_snd))
      (fun q => ⟨hcrm _,hcsm _⟩)
  have hF'c : Continuous (fun q : ℝ × ℝ => F' (cr q.1) (cs q.2)) :=
    hc'.comp_continuous ((hcr.comp continuous_fst).prodMk (hcs.comp continuous_snd))
      (fun q => ⟨hcrm _,hcsm _⟩)
  have hEc : Continuous (Function.uncurry E) := by
    change Continuous (fun q : ℝ × ℝ => F (cr q.1) (cs q.2)+
      F' (cr q.1) (cs q.2)*arctan (q.1-cr q.1))
    exact hFc.add (hF'c.mul (continuous_arctan.comp (continuous_fst.sub (hcr.comp continuous_fst))))
  have hE'c : Continuous (Function.uncurry E') := by
    change Continuous (fun q : ℝ × ℝ => F' (cr q.1) (cs q.2)*(1/(1+(q.1-cr q.1)^2)))
    exact hF'c.mul (continuous_const.div (by fun_prop) (fun q => by positivity))
  have hEd : ∀ r s, HasDerivAt (fun r => E r s) (E' r s) r := by
    intro r s
    exact hasDerivAt_arctanExt hab (fun y hy => hd y hy (cs s) (hcsm s)) r
  have hEeq : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, E r s = F r s := by
    intro r hr s hs
    dsimp [E,arctanExt]
    rw [show max a (min r b) = r from hcre r hr,hcse s hs]
    simp
  have hE'eq : ∀ s ∈ Icc c d, E' x s = F' x s := by
    intro s hs
    simp [E',hcre x ⟨hx.1.le,hx.2.le⟩,hcse s hs]
  have h := hasDerivAt_movingIntegral hEc hE'c hEd hlo hhi
  have he : (fun r => ∫ s in lo r..hi r, F r s) =ᶠ[𝓝 x]
      (fun r => ∫ s in lo r..hi r, E r s) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,
      hlo.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hlo_mem.1 hlo_mem.2),
      hhi.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hhi_mem.1 hhi_mem.2)] with r hr hrl hrh
    apply intervalIntegral.integral_congr
    intro s hs
    exact (hEeq r ⟨hr.1.le,hr.2.le⟩ s (uIcc_subset_Icc ⟨hrl.1.le,hrl.2.le⟩ ⟨hrh.1.le,hrh.2.le⟩ hs)).symm
  convert h.congr_of_eventuallyEq he using 1
  rw [hEeq x ⟨hx.1.le,hx.2.le⟩ _ ⟨hhi_mem.1.le,hhi_mem.2.le⟩,
    hEeq x ⟨hx.1.le,hx.2.le⟩ _ ⟨hlo_mem.1.le,hlo_mem.2.le⟩]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  exact (hE'eq s (uIcc_subset_Icc ⟨hlo_mem.1.le,hlo_mem.2.le⟩ ⟨hhi_mem.1.le,hhi_mem.2.le⟩ hs)).symm

/-- Graph node GT-CT-S0 (L.253–258): an open neighbourhood of a compact vertical
segment contains a slightly enlarged closed rectangle. -/
lemma exists_rectangle_subset_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x c d : ℝ}
    (hcd : c ≤ d) (hseg : ({x} ×ˢ Icc c d) ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ (Icc (x-ε) (x+ε) ×ˢ Icc (c-ε) (d+ε)) ⊆ U := by
  obtain ⟨r,hr,hrU⟩ := (isCompact_singleton.prod isCompact_Icc).exists_thickening_subset_open hU hseg
  refine ⟨r/2,by positivity,?_⟩
  intro q hq
  apply hrU
  rw [Metric.mem_thickening_iff]
  let z := max c (min q.2 d)
  have hz : z ∈ Icc c d := ⟨le_max_left _ _,max_le hcd (min_le_right _ _)⟩
  refine ⟨(x,z),⟨mem_singleton x,hz⟩,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_lt
  · rw [abs_lt]
    constructor <;> linarith [hq.1.1,hq.1.2]
  · rw [abs_lt]
    have hzlo : q.2-r/2 ≤ z := by
      apply le_max_of_le_right
      exact le_min (by linarith) (by linarith [hq.2.2])
    have hzhi : z ≤ q.2+r/2 := by
      apply max_le
      · linarith [hq.2.1]
      · exact (min_le_left _ _).trans (by linarith)
    constructor <;> linarith

/-- Graph node GT-CT-S0 (L.253–258): the moving-interval rule on an arbitrary
open neighbourhood of the integration segment, using only a continuous parameter derivative. -/
lemma hasDerivAt_movingIntegral_open {F F' : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hc : ContinuousOn (Function.uncurry F) U)
    (hc' : ContinuousOn (Function.uncurry F') U)
    (hd : ∀ q ∈ U, HasDerivAt (fun r => F r q.2) (F' q.1 q.2) q.1)
    {lo hi : ℝ → ℝ} {lo' hi' x : ℝ} (hlo : HasDerivAt lo lo' x) (hhi : HasDerivAt hi hi' x)
    (hseg : ({x} ×ˢ uIcc (lo x) (hi x)) ⊆ U) :
    HasDerivAt (fun r => ∫ s in lo r..hi r, F r s)
      ((∫ s in lo x..hi x, F' x s)+F x (hi x)*hi'-F x (lo x)*lo') x := by
  obtain ⟨ε,hε,hrect⟩ := exists_rectangle_subset_open hU ((min_le_max : min (lo x) (hi x) ≤ max (lo x) (hi x))) hseg
  apply hasDerivAt_movingIntegral_local
    (a := x-ε) (b := x+ε) (c := min (lo x) (hi x)-ε) (d := max (lo x) (hi x)+ε)
    ⟨by linarith,by linarith⟩ (by linarith [(min_le_max : min (lo x) (hi x) ≤ max (lo x) (hi x))])
    (hc.mono hrect) (hc'.mono hrect)
    (fun r hr s hs => (hd (r,s) (hrect ⟨hr,hs⟩)).hasDerivWithinAt) hlo hhi
    ⟨by linarith [min_le_left (lo x) (hi x)],by linarith [le_max_left (lo x) (hi x)]⟩
    ⟨by linarith [min_le_right (lo x) (hi x)],by linarith [le_max_right (lo x) (hi x)]⟩

end CriticalCollapse.SideS3
