module

public import CriticalCollapse.Proofs.Defs146.Axc2bCalculus
public import CriticalCollapse.Proofs.Bnc04c.Localization

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Filter Topology Ode4 Bnc04b Bnc04c

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–792):
(E-c),(E-d),(E-e) on a product patch, with all actual second derivatives
and source terms computed on the original domain D. -/
theorem gtCtAxc2b_equations_on_patch {I J : Set ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ D) (hsub : I ×ˢ J ⊆ D)
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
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
    (hφ.mono hsub) (fun q hq => hrpos q (hsub hq)) hWS hp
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

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–792):
the three transport equations hold on the exact punctured quadrant, with
one-sided derivatives on both axes. No scalar C3 hypothesis is used. -/
theorem gtCtAxc2b_equations_punctured {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    HasDerivWithinAt (fun v => (r (p.1,v))^(3/2:ℝ)*M (p.1,v))
      ((r p)^(1/2:ℝ)*(-U r p*V (V φ) p + axc2bL2 D r φ p)/2)
      (Icc uEdge (uEdge+η)) p.2 ∧
    HasDerivWithinAt (fun u => (r (u,p.2))^(1/2:ℝ)*V (V φ) (u,p.2))
      ((r p)^(-(1/2):ℝ)*(-3*V r p*M p + axc2bL2 D r φ p)/2)
      (Icc (uEdge-η) uEdge) p.1 ∧
    HasDerivWithinAt (fun v => (r (p.1,v))^(1/2:ℝ)*U (U φ) (p.1,v))
      ((r p)^(-(1/2):ℝ)*(-3*U r p*M p + axc2bL1 D r φ p)/2)
      (Icc uEdge (uEdge+η)) p.2 := by
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  obtain ⟨hl,ht,hIn,hJn,hIc,hJc⟩ := bnc0904_punctured_patches (uEdge := uEdge) hη
  by_cases hleft : p.1 < uEdge
  · obtain ⟨hc,hd,he⟩ := gtCtAxc2b_equations_on_patch ordConnected_Ico ordConnected_Icc
      hIn hJc hD hl hr hφ hrpos hWave (p := p) ⟨⟨hp.1.1.1,hleft⟩,hp.1.2⟩
    refine ⟨hc,hd.mono_of_mem_nhdsWithin ?_,he⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hleft)] with u hu hult
    exact ⟨hu.1,hult⟩
  · have htop : uEdge < p.2 := by
      by_contra h
      have hx : p.1 = uEdge := le_antisymm hp.1.1.2 (le_of_not_gt hleft)
      have hy : p.2 = uEdge := le_antisymm (le_of_not_gt h) hp.1.2.1
      exact hp.2 (Prod.ext hx hy)
    obtain ⟨hc,hd,he⟩ := gtCtAxc2b_equations_on_patch ordConnected_Icc ordConnected_Ioc
      hIc hJn hD ht hr hφ hrpos hWave (p := p) ⟨hp.1.1,⟨htop,hp.1.2.2⟩⟩
    have hn : Ioc uEdge (uEdge+η) ∈ 𝓝[Icc uEdge (uEdge+η)] p.2 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htop)] with v hv hvgt
      exact ⟨hvgt,hv.2⟩
    exact ⟨hc.mono_of_mem_nhdsWithin hn,hd,he.mono_of_mem_nhdsWithin hn⟩

end CriticalCollapse.Defs146
