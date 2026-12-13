module

public import CriticalCollapse.Proofs.Axc2b167.Axis

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Filter Topology Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.794–806):
the derivative of the prescribed outgoing first scalar trace is the actual
within-domain Q1 on E2 away from c, including the outer endpoint. -/
theorem gtCtAxc2b_tangential_Q_trace {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    {Q : ℝ → ℝ}
    (he : ∀ t ∈ Ioc 0 η,
      Q t = partialV (bncPuncturedQuadrant uEdge η) φ (uEdge,uEdge+t))
    {t : ℝ} (ht : t ∈ Ioc 0 η) :
    derivWithin Q (Icc 0 η) t = partialV (bncPuncturedQuadrant uEdge η)
      (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,uEdge+t) := by
  let D := bncPuncturedQuadrant uEdge η
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hm : MapsTo (fun s => (uEdge,uEdge+s)) (Ioc 0 η) D := by
    intro s hs
    refine ⟨⟨⟨by linarith,le_rfl⟩,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩,?_⟩
    intro heq
    have hh := congrArg Prod.snd heq
    change uEdge+s=uEdge at hh
    linarith [hs.1]
  have hpath : HasDerivWithinAt (fun s : ℝ => (uEdge,uEdge+s)) (0,1) (Ioc 0 η) t :=
    (hasDerivWithinAt_const t (Ioc 0 η) uEdge).prodMk
      ((hasDerivWithinAt_id t (Ioc 0 η)).const_add uEdge)
  have hd := ((Calc.contDiffOn_partialV hD hφ).differentiableOn (by norm_num)
    _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hm
  change HasDerivWithinAt (fun s => partialV D φ (uEdge,uEdge+s))
    (partialV D (partialV D φ) (uEdge,uEdge+t)) (Ioc 0 η) t at hd
  have hdQ := hd.congr (fun s hs => he s hs) (he t ht)
  have hn : Ioc (0:ℝ) η ∈ 𝓝[Icc 0 η] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with s hs hsp
    exact ⟨hsp,hs.2⟩
  exact (hdQ.mono_of_mem_nhdsWithin hn).derivWithin ((uniqueDiffOn_Icc hη) t (Ioc_subset_Icc_self ht))

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760,L.781,L.794–806):
the ingoing first-trace derivative is minus the actual P1, because x=u*-u.
The assertion is within the closed source edge interval. -/
theorem gtCtAxc2b_tangential_P_trace {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    {P : ℝ → ℝ}
    (he : ∀ t ∈ Ioc 0 η,
      P t = partialU (bncPuncturedQuadrant uEdge η) φ (uEdge-t,uEdge))
    {t : ℝ} (ht : t ∈ Ioc 0 η) :
    -derivWithin P (Icc 0 η) t = partialU (bncPuncturedQuadrant uEdge η)
      (partialU (bncPuncturedQuadrant uEdge η) φ) (uEdge-t,uEdge) := by
  let D := bncPuncturedQuadrant uEdge η
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hm : MapsTo (fun s => (uEdge-s,uEdge)) (Ioc 0 η) D := by
    intro s hs
    refine ⟨⟨⟨by linarith [hs.2],by linarith [hs.1]⟩,⟨le_rfl,by linarith⟩⟩,?_⟩
    intro heq
    have hh := congrArg Prod.fst heq
    change uEdge-s=uEdge at hh
    linarith [hs.1]
  have hpath : HasDerivWithinAt (fun s : ℝ => (uEdge-s,uEdge)) (-1,0) (Ioc 0 η) t := by
    convert ((hasDerivWithinAt_const t (Ioc 0 η) uEdge).sub
      (hasDerivWithinAt_id t (Ioc 0 η))).prodMk
      (hasDerivWithinAt_const t (Ioc 0 η) uEdge) using 1 <;> norm_num
  have hd := ((Calc.contDiffOn_partialU hD hφ).differentiableOn (by norm_num)
    _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hm
  have hedir : ((-1,0) : ℝ × ℝ) = -(1,0) := by ext <;> norm_num
  simp only [hedir,map_neg] at hd
  change HasDerivWithinAt (fun s => partialU D φ (uEdge-s,uEdge))
    (-partialU D (partialU D φ) (uEdge-t,uEdge)) (Ioc 0 η) t at hd
  have hdP := hd.congr (fun s hs => he s hs) (he t ht)
  have hn : Ioc (0:ℝ) η ∈ 𝓝[Icc 0 η] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with s hs hsp
    exact ⟨hsp,hs.2⟩
  have hh := (hdP.mono_of_mem_nhdsWithin hn).derivWithin
    ((uniqueDiffOn_Icc hη) t (Ioc_subset_Icc_self ht))
  rw [hh,neg_neg]

end CriticalCollapse.Axc2b167
