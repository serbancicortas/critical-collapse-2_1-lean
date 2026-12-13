module

public import CriticalCollapse.Proofs.BdFam.Powers
public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.BdFam

/-- The source constant C7, P65-BONDI-DIFFS L.139. -/
def c7 (C4 C6 kappa : ℝ) : ℝ := C4 + C6 * (kappa + 1)

/-- The common source constant C_BD, P65-BONDI-DIFFS L.203. Its arguments
are fixed background constants and contain no epsilon or initial-cone input. -/
def cBD (C4 C6 kappa : ℝ) : ℝ := max (C4 + c7 C4 C6 kappa + 1) (C4 + 1)

/-- The source epsilon_BD, P65-BONDI-DIFFS L.204: minimum of 1/16 and
the four landed supremum cutoffs. For n>=4, p_*=1/n (proved in Weighted).
C9 is the gammabar slope constant and C12 the weighted n-phi constant. -/
noncomputable def epsilonBD (n eta KV kappa C8 C9 C12 : ℝ) : ℝ :=
  min (1 / 16) (min
    (BdSmall2.epsBarSup (1 / (2 * n)) (KV ^ (1 / 2 : ℝ))) (min
    (BdSmall2.epsBarSup (eta / (200 * n)) (C8 * KV)) (min
    (BdSmall2.epsBarSup (1 / (2 * n)) (C9 * (kappa + 1) * KV))
    (BdSmall2.epsBarSup (1 / n) C12))))

/-- The corrected source epsilon_BD prime, BDFAM-CLOSE section 2.4 and
the BD-CONST contract: intersect with the radius and slope thresholds. -/
noncomputable def epsilonBDPrime (n eta KV kappa C8 C9 C12 epsR epsS : ℝ) : ℝ :=
  min (epsilonBD n eta KV kappa C8 C9 C12) (min epsR epsS)

/-- Graph node BD-CONST (P65-BONDI-DIFFS section 2.7, BDFAM-CLOSE
section 2.4): the exact source constants and corrected common threshold
are positive, dominate all three family coefficients, and obey every
inherited cutoff. Neither definition has an initial-cone argument. -/
theorem bdConst {n eta KV kappa C4 C6 C8 C9 C12 epsR epsS : ℝ}
    (hn : 0 < n) (heta : 0 < eta) (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa)
    (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hC8 : 1 ≤ C8)
    (hC9 : 1 ≤ C9) (hC12 : 1 ≤ C12) (hR : 0 < epsR) (hS : 0 < epsS) :
    0 < cBD C4 C6 kappa ∧
    C4 + c7 C4 C6 kappa + 1 ≤ cBD C4 C6 kappa ∧
    C4 + 1 ≤ cBD C4 C6 kappa ∧
    0 < epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤ 1 / 16 ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤
      BdSmall2.epsBarSup (1 / (2 * n)) (KV ^ (1 / 2 : ℝ)) ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤
      BdSmall2.epsBarSup (eta / (200 * n)) (C8 * KV) ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤
      BdSmall2.epsBarSup (1 / (2 * n)) (C9 * (kappa + 1) * KV) ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤
      BdSmall2.epsBarSup (1 / n) C12 ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤ epsR ∧
    epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS ≤ epsS := by
  have hp : 0 < 1 / (2 * n) := by positivity
  have hm1 : 1 ≤ KV ^ (1 / 2 : ℝ) := Real.one_le_rpow hKV (by norm_num)
  have hm2 : 1 ≤ C8 * KV := one_le_mul_of_one_le_of_one_le hC8 hKV
  have hm3 : 1 ≤ C9 * (kappa + 1) * KV :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC9 (by linarith)) hKV
  have h1 := (BdSmall2.bdSmall_epsBarSup_bounds hp hm1).1
  have h2 := (BdSmall2.bdSmall_epsBarSup_bounds (by positivity : 0 < eta / (200 * n)) hm2).1
  have h3 := (BdSmall2.bdSmall_epsBarSup_bounds hp hm3).1
  have h4 := (BdSmall2.bdSmall_epsBarSup_bounds (by positivity : 0 < 1 / n) hC12).1
  have hbd : 0 < epsilonBD n eta KV kappa C8 C9 C12 := by
    dsimp [epsilonBD]
    positivity
  have hprime : 0 < epsilonBDPrime n eta KV kappa C8 C9 C12 epsR epsS := by
    dsimp [epsilonBDPrime]
    positivity
  refine ⟨?_, le_max_left _ _, le_max_right _ _, hprime, ?_⟩
  · exact (by linarith : 0 < C4 + 1).trans_le (le_max_right _ _)
  · dsimp [epsilonBDPrime, epsilonBD]
    repeat' constructor
    all_goals simp only [min_le_iff, le_refl, true_or, or_true]

/-- Graph node BD-CONST, uniform assembly (P65-BONDI-DIFFS L.203–208):
the same C_BD and threshold work for all epsilon, initial cones and points.
The bound functions are the absolute family differences. The source
admissibility predicate is left as a parameter, so it can retain every
strict inherited cone restriction without changing the chosen constants. -/
theorem bdConst_assemble {C4 C6 kappa threshold epsR epsS eta alpha : ℝ}
    {admissible : ℝ → ℝ → ℝ → ℝ → Prop}
    {dk : ℝ → ℝ → ℝ → KFamily → ℝ}
    {dg dn : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hkappa : 0 ≤ kappa)
    (hBDK : ∀ eps, 0 < eps → eps ≤ threshold → ∀ uIn u v,
      admissible eps uIn u v → ∀ q,
        dk eps uIn u q ≤ (C4 + c7 C4 C6 kappa + 1) * eps * |u| ^ (-q.weight - eta))
    (hBDGbar : ∀ eps, 0 < eps → eps ≤ threshold → ∀ uIn u v,
      admissible eps uIn u v → dg eps uIn u v ≤ (C4 + 1) * eps * |u| ^ (2 - eta))
    (hBDNphi : ∀ eps, 0 < eps → eps ≤ threshold → ∀ uIn u v,
      admissible eps uIn u v → dn eps uIn u v ≤ (C4 + 1) * eps * |u| ^ (1 - alpha - eta)) :
    ∀ eps, 0 < eps → eps ≤ min threshold (min epsR epsS) → ∀ uIn u v,
      admissible eps uIn u v →
      (∀ q, dk eps uIn u q ≤ cBD C4 C6 kappa * eps * |u| ^ (-q.weight - eta)) ∧
      dg eps uIn u v ≤ cBD C4 C6 kappa * eps * |u| ^ (2 - eta) ∧
      dn eps uIn u v ≤ cBD C4 C6 kappa * eps * |u| ^ (1 - alpha - eta) := by
  intro eps heps hcut uIn u v hadm
  have he : eps ≤ threshold := hcut.trans (min_le_left _ _)
  refine ⟨fun q => (hBDK eps heps he uIn u v hadm q).trans ?_,
    (hBDGbar eps heps he uIn u v hadm).trans ?_,
    (hBDNphi eps heps he uIn u v hadm).trans ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ heps.le
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_max_right _ _

end CriticalCollapse.BdFam
