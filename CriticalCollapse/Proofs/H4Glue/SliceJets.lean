module

public import CriticalCollapse.Proofs.H4Glue.ExteriorSource

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- Graph nodes H4-RII/H4-EXT (H4-CHECK L196–246): frozen V jets
on a solution rectangle equal the one-dimensional within-interval jets
of its outgoing slice, including both endpoints. -/
theorem h4Glue_slice_jets {Q : Rectangle} {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f Q.domain) {u : ℝ} (hu : u ∈ Q.I)
    (j : ℕ) (hj : j ≤ k) :
    EqOn (iteratedDerivWithin j (fun t => f (u,t)) Q.J)
      (fun t => v Q j f (u,t)) Q.J := by
  induction j with
  | zero => intro t _; rfl
  | succ j ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    have he := derivWithin_congr (ih (by omega)) (ih (by omega) ht)
    rw [he]
    have hreg : ContDiffOn ℝ 1 (v Q j f) Q.domain :=
      v_regular Q j 1 (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    have hd := Calc.hasDerivWithinAt_slice_partialV hu
      ((hreg.differentiableOn one_ne_zero) (u,t) ⟨hu,ht⟩)
    simpa only [v,Function.iterate_succ_apply',Rectangle.domain] using hd.derivWithin
      (Calc.uniqueDiffOn_of_ordConnected Q.ordJ Q.nontrivialJ t ht)

/-- Graph node H4-EXT (H4-CHECK L237–243): identify the physical
second transport jet with the classical second within-cone jet using
only C3 scalar/C4 radius. This is the trace used by dominated recovery. -/
theorem h4Ext_second_transport_trace {Q : Rectangle} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) {u : ℝ} (hu : u ∈ Q.I) :
    EqOn (fun t => v Q 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,t))
      (iteratedDerivWithin 2
        (fun t => Real.sqrt (r (u,t))*derivWithin (fun v => φ (u,v)) Q.J t) Q.J) Q.J := by
  have hi := inputs_of_solution hsol hr
  have hF : ContDiffOn ℝ 2 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) Q.domain :=
    ((hi.r_regular.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')).mul
      (Calc.contDiffOn_partialV Q.unique hi.phi_regular)
  have hφ1 := h4Glue_slice_jets (k := 3) hi.phi_regular hu 1 (by norm_num)
  have he : EqOn (fun t => Real.sqrt (r (u,t))*partialV Q.domain φ (u,t))
      (fun t => Real.sqrt (r (u,t))*derivWithin (fun v => φ (u,v)) Q.J t) Q.J := by
    intro t ht
    exact congrArg (fun z => Real.sqrt (r (u,t))*z)
      (by simpa only [iteratedDerivWithin_one,v,Function.iterate_one] using (hφ1 ht).symm)
  intro t ht
  exact ((h4Glue_slice_jets hF hu 2 le_rfl ht).symm).trans
    (iteratedDerivWithin_congr he ht)

/-- Graph node H4-EXT (H4-CHECK L240–243): the V derivative
of the physical Q2 jet is the continuous Q3 jet, at source C3 scalar
regularity and with a within derivative at V=0. -/
theorem h4Ext_second_source_derivative {Q : Rectangle} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) :
    VD Q (v Q 2 (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))))
      (v Q 3 (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p)))) := by
  exact vd_partial Q ((h4Ext_source_third_continuous hsol hr).1.differentiableOn one_ne_zero)

end CriticalCollapse.H4Glue
