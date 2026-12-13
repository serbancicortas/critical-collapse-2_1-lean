module

public import CriticalCollapse.Proofs.LocexJet2.Determination

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset

/-- Evaluation of a rational polynomial using variable 0 for |Λ| and variable
k>0 for F^(k), source. -/
noncomputable def evaluateJetPolynomial (p : MvPolynomial ℕ ℚ) (s : JetParameters)
    (t : ℝ) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ)
    (fun k => if k = 0 then |s.Λ| else iteratedDerivWithin k s.F s.I t) p

/-- Graph node LOCEX-JET, J-det:
for each derivative order there are three actual multivariate polynomials over ℚ,
chosen universally before the trace system. Every variable index is at most that
order, so the polynomials use only |Λ| and F′ through F^(n). -/
theorem locexJet_rational_polynomial_determination (n : ℕ) :
    ∃ pR pW pP : MvPolynomial ℕ ℚ,
      (∀ k ∈ pR.vars, k ≤ n) ∧ (∀ k ∈ pW.vars, k ≤ n) ∧
      (∀ k ∈ pP.vars, k ≤ n) ∧
      ∀ s : JetSystem,
        EqOn (s.R n) (evaluateJetPolynomial pR s.toJetParameters) s.I ∧
        EqOn (s.W n) (evaluateJetPolynomial pW s.toJetParameters) s.I ∧
        (0 < n → EqOn (s.P n) (evaluateJetPolynomial pP s.toJetParameters) s.I) := by
  obtain ⟨⟨pR,hR,hRe⟩,⟨pW,hW,hWe⟩,hP⟩ := locexJet_universal_polynomials n
  have hP' : ∃ pP : JetPolynomial, pP.order ≤ n ∧
      ∀ s : JetSystem, 0 < n → EqOn (s.P n) (pP.realize s.toJetParameters) s.I := by
    by_cases hn : 0 < n
    · obtain ⟨pP,hP,hPe⟩ := hP hn
      exact ⟨pP,hP,fun s _ => hPe s⟩
    · exact ⟨.rat 0,Nat.zero_le _,fun _ h => False.elim (hn h)⟩
  obtain ⟨pP,hP,hPe⟩ := hP'
  have he : ∀ (p : JetPolynomial) (s : JetParameters) (t : ℝ),
      evaluateJetPolynomial p.toMvPolynomial s t = p.realize s t := by
    intro p s t
    unfold evaluateJetPolynomial JetPolynomial.realize
    convert p.eval_toMvPolynomial |s.Λ| (fun k => iteratedDerivWithin (k+1) s.F s.I t) using 2
    funext k
    split_ifs with hk
    · rfl
    · congr 1; omega
  refine ⟨pR.toMvPolynomial,pW.toMvPolynomial,pP.toMvPolynomial,
    fun k hk => (pR.vars_le_order k hk).trans hR,
    fun k hk => (pW.vars_le_order k hk).trans hW,
    fun k hk => (pP.vars_le_order k hk).trans hP,?_⟩
  intro s
  exact ⟨fun t ht => (hRe s ht).trans (he pR s.toJetParameters t).symm,
    fun t ht => (hWe s ht).trans (he pW s.toJetParameters t).symm,
    fun hn t ht => (hPe s hn ht).trans (he pP s.toJetParameters t).symm⟩

end CriticalCollapse.LocexJet2
