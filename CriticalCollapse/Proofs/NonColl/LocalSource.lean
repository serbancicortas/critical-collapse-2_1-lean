module

public import CriticalCollapse.Proofs.NonColl.LocalExistence

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258 Filter

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(L.2383): the full BN-07 conclusion, including C2 uniqueness, gives a
solution of the prescribed mixed data in an ordinary relative neighbourhood
of the entire cone and centre. Relative openness and coordinate traces are
derived in the proof, rather than placed in a named predecessor premise. -/
theorem nonCollapsingDataDefinition_localExistence_of_inputs
    {c ε Λ uIn uEps X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps) (huEps : uEps < 0) (hX : uEps < X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc uEps X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc uEps X₂))
    (hRay : ∀ v ∈ Icc uEps X₂, GtCore148.edgeRay (Icc uEps X₂) XL v = 0)
    (hvertex : (XL uEps).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc uEps X₂) uEps = 1/2 ∧
      (XL uEps).2.1 = 0)
    (hrpos : ∀ v ∈ Ioc uEps X₂, 0 < (XL v).1)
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
        EqOn φ' φ (Geom.kM (uEps-δ) uEps (uEps+δ)))) :
    ∃ (N : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsBackwardSolution c ε Λ uEps N Ω r φ
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1)
        (fun v => (XL v).2.2) ∧
      ∀ p ∈ Geom.dataM uIn uEps X₂, N ∈ nhdsWithin p (Geom.kM uIn uEps X₂) := by
  obtain ⟨N,O,hO,hNO,hdata,Ω,r,φ,hs,hc,hcone⟩ :=
    nonCollapsingDataDefinition_localNeighbourhood_of_inputs
      hΛ hu huEps hX hXL hrXL hRay hvertex hrpos hBN07
  refine ⟨N,Ω,r,φ,⟨hs,hc,?_⟩,?_⟩
  · intro v hp
    have hpK : (uEps,v) ∈ Geom.kM uIn uEps X₂ := (hNO ▸ hp).2
    have hh := hcone v ⟨hpK.2.2.1,hpK.2.2.2⟩
    have hr := congrArg Prod.fst hh
    have hlog := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hh
    have hφ := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hh
    refine ⟨?_,hr,hφ⟩
    change Ω (uEps,v) = Real.exp (XL v).2.1
    rw [← hlog,Real.exp_log (hs.2.2.2.2.2.1 _ hp)]
  · intro p hp
    have hpO : p ∈ O := (hNO ▸ hdata hp).1
    rw [hNO]
    simpa only [inter_comm] using
      inter_mem_nhdsWithin (Geom.kM uIn uEps X₂) (hO.mem_nhds hpO)

end CriticalCollapse.NonColl
