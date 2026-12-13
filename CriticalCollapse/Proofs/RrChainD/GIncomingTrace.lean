module

public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-CLOSE §4.2. Equality of values on the same horizontal
characteristic determines the frozen tangential derivative, even
when the two constant outgoing coordinates are different. -/
theorem strip2G_horizontalTracePartialU {I : Set ℝ} {P Q : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {u V w : ℝ}
    (hI : UniqueDiffOn ℝ I) (hu : u ∈ I)
    (hP : ∀ s ∈ I, (s,V) ∈ P) (hQ : ∀ s ∈ I, (s,w) ∈ Q)
    (hf : DifferentiableWithinAt ℝ f P (u,V))
    (hg : DifferentiableWithinAt ℝ g Q (u,w))
    (he : ∀ s ∈ I, f (s,V) = g (s,w)) :
    partialU P f (u,V) = partialU Q g (u,w) := by
  have hLine (z : ℝ) : HasDerivWithinAt (fun s : ℝ => (s,z)) (1,0) I u :=
    (hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I z)
  have hfd := (hf.hasFDerivWithinAt.comp_hasDerivWithinAt u (hLine V) hP).derivWithin (hI u hu)
  have hgd := (hg.hasFDerivWithinAt.comp_hasDerivWithinAt u (hLine w) hQ).derivWithin (hI u hu)
  calc
    partialU P f (u,V) = derivWithin (fun s => f (s,V)) I u := hfd.symm
    _ = derivWithin (fun s => g (s,w)) I u := derivWithin_congr he (he u hu)
    _ = partialU Q g (u,w) := hgd

/-- STRIP2-CLOSE §4.2 and RR-F1-L4. The actual renormalized incoming
scalar trace has the same tangential jet as the source incoming edge.
The same value identity gives the u-derivative of radius on the whole
strip. Both results include the corners by within-domain differentiation. -/
theorem strip2G_actualChartTangential {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    (∀ p ∈ Dw, partialU Dw rw p = partialU E.domainEps E.radiusEps (p.1,fi p.2)) ∧
    (∀ u ∈ Icc uIn uEnd, partialU Dw φw (u,w VC) = partialU E.domainEps E.phiEps (u,VC)) := by
  intro w fi Dw rw φw
  have hChart := strip2G_actualChartC4 (a := a) E hVC hV0
  have hsol := strip2G_actualChartSolution (a := a) E hu hVC hV0 hcover
  have hLeft : w VC ≤ 0 := by
    have hV : VC ∈ Icc VC 0 := ⟨le_rfl,hVC.le⟩
    exact (hChart.mapsTo hV).2
  have trace {f : ℝ × ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
      (hf : ContDiffOn ℝ k f E.domainEps)
      (hfw : ContDiffOn ℝ k (fun p => f (p.1,fi p.2)) Dw) :
      ∀ u ∈ Icc uIn uEnd, ∀ y ∈ Icc (w VC) 0,
        partialU Dw (fun p => f (p.1,fi p.2)) (u,y) =
          partialU E.domainEps f (u,fi y) := by
    intro u hu' y hy
    have hs (s : ℝ) (hs : s ∈ Icc uIn uEnd) : (s,y) ∈ Dw := ⟨hs.1,hs.2,hy⟩
    have ht (s : ℝ) (hs : s ∈ Icc uIn uEnd) : (s,fi y) ∈ E.domainEps :=
      hcover ⟨hs.1,hs.2,hChart.mapsTo_inv hy⟩
    have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
    have hkn : (k : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hk').ne'
    exact strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hu) hu' hs ht
      (hfw.differentiableOn hkn _ (hs u hu')) (hf.differentiableOn hkn _ (ht u hu'))
      (fun _ _ => rfl)
  refine ⟨fun p hp => trace (by norm_num : 1 ≤ 4) E.solutionEps.2.2.2.1 hsol.2.2.2
    p.1 ⟨hp.1,hp.2.1⟩ p.2 hp.2.2,?_⟩
  intro u hu'
  have H := trace (by norm_num : 1 ≤ 3) E.solutionEps.2.2.2.2.1 hsol.2.1 u hu'
    (w VC) ⟨le_rfl,hLeft⟩
  have hInv : fi (w VC) = VC := hChart.leftInvOn ⟨le_rfl,hVC.le⟩
  rwa [hInv] at H

end CriticalCollapse.RrChainD
