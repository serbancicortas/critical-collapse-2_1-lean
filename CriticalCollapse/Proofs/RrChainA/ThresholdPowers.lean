module

public import CriticalCollapse.Proofs.Rrx294.SmallCutoff
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainA
open Elem NCData Rrx294

/-- Graph node RR-P, P1(iii) (P63-65-RERUNS L85–92): a positive
fixed power of the literal source cutoff is at most epsilon squared after
one epsilon threshold chosen before the varying epsilon. -/
theorem rrP_cutoffPowerSquared {b : ℝ} (hb : 0 < b) :
    ∃ epsB > 0, ∀ eps : ℝ, 0 < eps → eps ≤ epsB → |uEps eps|^b ≤ eps^2 := by
  obtain ⟨epsB,hepsB,HB⟩ := rrP_cutoffPower_threshold (half_pos hb)
  refine ⟨epsB,hepsB,?_⟩
  intro eps heps hcut
  have hB := HB eps heps hcut
  have hs : (|uEps eps|^(b/2))^2 ≤ eps^2 :=
    sq_le_sq₀ (Real.rpow_nonneg (abs_nonneg _) _) heps.le |>.mpr hB
  have heq : |uEps eps|^b = (|uEps eps|^(b/2))^2 := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    congr 1
    ring
  exact heq ▸ hs

/-- Graph node RR-P, P1(iii) (P63-65-RERUNS L85–92): one common
epsilon cutoff, depending only on n and the already chosen positive eta,
gives both source power inequalities for every admissible c and epsilon.
The eta choice precedes the threshold, the cone and epsilon. -/
theorem rrP_commonCutoffPowers {n : ℕ} (hn : 4 ≤ n) {eta : ℝ} (heta : 0 < eta) :
    ∃ epsB > 0, epsB ≤ 1/16 ∧ ∀ c eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB →
      |uEps eps|^(2-c^2*(c^2+1)) ≤ eps ∧
      |uEps eps|^(eta/(40*(n : ℝ))) ≤ eps^2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨e1,he1,H1⟩ := rrP_cutoffPower_threshold (one_div_pos.mpr hn0)
  obtain ⟨e2,he2,H2⟩ := rrP_cutoffPowerSquared (div_pos heta (by positivity : 0 < 40*(n : ℝ)))
  refine ⟨min (1/16) (min e1 e2),lt_min (by norm_num) (lt_min he1 he2),min_le_left _ _,?_⟩
  intro c eps hc heps hcut
  have hU : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hU1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have hc1 : c^2 < 1 := (rrP_sourceParameterBounds hn hc).2
  have hrel : 1/(n : ℝ) = 2*(1-c^2) := by
    rw [hc]
    field_simp
    ring
  have hmargin : 1/(n : ℝ) ≤ 2-c^2*(c^2+1) := by
    rw [hrel]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  refine ⟨?_,H2 eps heps (hcut.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  exact (Real.rpow_le_rpow_of_exponent_ge hU hU1 hmargin).trans
    (H1 eps heps (hcut.trans ((min_le_right _ _).trans (min_le_left _ _))))

end CriticalCollapse.RrChainA
