module

public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set GarfExact DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#explicit-solution
(arXiv v1 L.1048-1049; GARF-CLOSE L225-L231): derivative of the prescribed centre datum. -/
theorem phiCenterLog_deriv (c : ℝ) {u : ℝ} (hu : u < 0) :
    deriv (phiCenterLog c) u = -c / u := by
  have h := ((hasDerivAt_id u).neg.log (neg_ne_zero.mpr (ne_of_lt hu))).const_mul (-c)
  have hd : HasDerivAt (phiCenterLog c) (-c / u) u := by
    convert h using 1
    · funext y
      rfl
    · simp only [Pi.neg_apply, id_eq, neg_div_neg_eq]
      ring
  exact hd.deriv

/-- Graph node P:garfinkle-approximation-proposition#explicit-solution
(arXiv v1 L.866-877, L1022-L1024; GARF-CLOSE L225-L231): the explicit triple has
exactly the frozen centre-data predicate. -/
theorem explicit_center (c : ℝ) :
    HasCenterData D0 (phiCenterLog c) (lapse c) radius (phi c) := by
  constructor
  · intro p hp
    obtain ⟨hr, -, hz⟩ := garfExact_radius_sign hp
    exact ⟨hr, hz⟩
  · rintro ⟨u,v⟩ hp huv
    dsimp at huv
    subst v
    obtain ⟨-, -, hrv, hf, hfu, hfv, hQ, -, hQu, hQv⟩ := garfExact_centre c u hp.2
    rw [phiCenterLog_deriv c hp.2]
    refine ⟨hrv, hf, ?_, ?_, hQ, hQu, hQv⟩
    · rw [hfu]
      ring
    · rw [hfv]
      ring

/-- Graph node P:garfinkle-approximation-proposition#explicit-solution
(arXiv v1 L.1081-1083, Remark L1030-L1032): all five equations and all centre data
for every real parameter, in exactly the frozen statement. -/
theorem garfinkleSolves_proof (c : ℝ) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 garfinkleDomain (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c)) ∧
    HasCenterData garfinkleDomain (phiCenterLog c) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c) := by
  change (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 D0 (garfinkleOmega2 c) radius
      (garfinklePhi c)) ∧
    HasCenterData D0 (phiCenterLog c) (garfinkleOmega2 c) radius (garfinklePhi c)
  constructor
  · intro k hk
    exact solution_congr (lapse_eq c) (fun _ _ => rfl) (phi_eq c) (garfExact_solution c k hk)
  · obtain ⟨hsign, hcen⟩ := explicit_center c
    refine ⟨hsign, ?_⟩
    intro p hp he
    rw [phi_eq c hp, eqOn_partialU (phi_eq c) hp, eqOn_partialV (phi_eq c) hp,
      lapse_eq c hp, eqOn_partialU (lapse_eq c) hp, eqOn_partialV (lapse_eq c) hp]
    exact hcen p hp he

end CriticalCollapse.GarfProv
