module

public import CriticalCollapse.Proofs.NonColl.MixedCorner
public import CriticalCollapse.Proofs.NonColl.SingleSolution

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258 Geom

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE sections 2 and 6): complete common-chart continuation from
source cone data and the full BN-07 and BNASM-B2 conclusions. The corner
solution, the source MixedData and the collar are constructed internally.
Both BNASM-B2 bounds are retained on their source regions: the
comparison region and the full natural exterior strip. The geometric
cover assembles those bounds internally, including the full width. The result is one maximal backward solution on the entire mixed
domain; its C3/C4 regularity and uniqueness are conclusions. Physical
DM6 chart identification and the common epsilon threshold remain open. -/
theorem mainNoncollapsingProposition_fullMixedExistence_of_inputs
    {c ε Λ uIn uEps X₂ κ : ℝ} {RSharp : Set (ℝ × ℝ)} {XL : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps) (huEps : uEps < 0) (hX : uEps < X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc uEps X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc uEps X₂))
    (hRay : ∀ v ∈ Icc uEps X₂, GtCore148.edgeRay (Icc uEps X₂) XL v = 0)
    (hvertex : (XL uEps).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc uEps X₂) uEps = 1/2 ∧
      (XL uEps).2.1 = 0)
    (hcone : ∀ v ∈ Icc uEps X₂,
      0 < derivWithin (fun w => (XL w).1) (Icc uEps X₂) v)
    (hBN07 : ∃ δ > 0, ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω r φ ∧
      HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) (phiCenterLog ((1-ε)*c)) Ω r φ ∧
      (∀ v ∈ Icc uEps (uEps+δ), (r (uEps,v), Real.log (Ω (uEps,v)),
        φ (uEps,v)) = XL v) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω' r' φ' →
        HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) (phiCenterLog ((1-ε)*c)) Ω' r' φ' →
        (∀ v ∈ Icc uEps (uEps+δ), (r' (uEps,v), Real.log (Ω' (uEps,v)),
          φ' (uEps,v)) = XL v) →
        EqOn Ω' Ω (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn r' r (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn φ' φ (Geom.kM (uEps-δ) uEps (uEps+δ))))
    (hcover : kM uIn uEps X₂ ⊆ RSharp ∪ (Icc uIn uEps ×ˢ Icc κ X₂))
    (hBNASMB2 :
      ∀ d : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d →
      ∀ δc aN : ℝ, 0 < δc → 0 < aN →
        mixedCollar uIn uEps X₂ δc aN ⊆ d.domain →
        ∃ M : ℝ,
          (∀ p ∈ (d.domain ∩ RSharp) \
            mixedCollar uIn uEps X₂ (δc/4) (aN/2), d.lapse p ≤ M) ∧
          (∀ p ∈ (d.domain ∩ (Icc uIn uEps ×ˢ Icc κ X₂)) \
            mixedCollar uIn uEps X₂ (δc/4) (aN/2), d.lapse p ≤ M)) :
    ∃ d : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
      centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = kM uIn uEps X₂ ∧
      IsBackwardSolution c ε Λ uEps d.domain d.lapse d.radius d.scalar
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) ∧
      ContDiffOn ℝ 3 d.lapse (kM uIn uEps X₂) ∧
      ContDiffOn ℝ 4 d.radius (kM uIn uEps X₂) ∧
      ContDiffOn ℝ 3 d.scalar (kM uIn uEps X₂) ∧
      (∀ e : BackwardDevelopment 3 Λ (kM uIn uEps X₂) (dataM uIn uEps X₂)
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
        e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
          EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain) := by
  have ha : ContDiffOn ℝ ⊤ (phiCenterLog ((1-ε)*c)) (Icc uIn uEps) := by
    unfold phiCenterLog
    apply contDiffOn_const.mul
    apply contDiffOn_id.neg.log
    intro t ht
    change -t ≠ 0
    linarith [ht.2]
  have hmono : StrictMonoOn (fun v => (XL v).1) (Icc uEps X₂) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc uEps X₂) hrXL.continuousOn
      (fun x hx => ((hrXL.differentiableOn (by norm_num) x (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
      (fun x hx => hcone x (interior_subset hx))
  have hrpos : ∀ v ∈ Ioc uEps X₂, 0 < (XL v).1 := by
    intro v hv
    have hh := hmono (left_mem_Icc.mpr hX.le) ⟨hv.1.le,hv.2⟩ hv.1
    change (XL uEps).1 < (XL v).1 at hh
    rwa [hvertex.1] at hh
  obtain ⟨η,Ω,r,φ,hdata⟩ := nonCollapsingDataDefinition_mixedCorner_of_inputs
    hu hX ha hXL hrXL hRay hvertex hrpos hBN07
  apply mainNoncollapsingProposition_existenceSingleSolution_of_inputs hΛ huEps hdata hcone
  intro d hd δc aN hδc haN hcol
  obtain ⟨M,hM,hExt⟩ := hBNASMB2 d hd δc aN hδc haN hcol
  refine ⟨M,hM,?_⟩
  rintro p ⟨⟨hp,hpK⟩,hn⟩
  rcases hcover hpK with hsharp | hext
  · exact hM p ⟨⟨hp,hsharp⟩,hn⟩
  · exact hExt p ⟨⟨hp,hext⟩,hn⟩

end CriticalCollapse.NonColl
