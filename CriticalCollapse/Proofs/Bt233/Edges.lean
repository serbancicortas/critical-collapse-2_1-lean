module

public import CriticalCollapse.Proofs.Ren227.Main

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2055): differentiating a zero data trace tangentially gives zero,
using the frozen derivative on the actual domain of existence. -/
theorem partialU_zero_on_trace {I : Set ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {v : ℝ}
    (hI : UniqueDiffOn ℝ I) (hD : ∀ u ∈ I, (u,v) ∈ D)
    (hz : ∀ u ∈ I, f (u,v) = 0) {u : ℝ} (hu : u ∈ I) :
    partialU D f (u,v) = 0 := by
  by_cases hf : DifferentiableWithinAt ℝ f D (u,v)
  · have hl : HasDerivWithinAt (fun t : ℝ => (t,v)) (1,0) I u :=
      (hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I v)
    have hd : HasDerivWithinAt (fun t => f (t,v)) (partialU D f (u,v)) I u :=
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hl hD
    have he : EqOn (fun t => f (t,v)) (fun _ => (0 : ℝ)) I := hz
    have hzero := (hasDerivWithinAt_const u I (0 : ℝ)).congr he (hz u hu)
    exact (hd.derivWithin (hI u hu)).symm.trans (hzero.derivWithin (hI u hu))
  · simp only [partialU, fderivWithin_zero_of_not_differentiableWithinAt hf,
      zero_apply]

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2055): all frozen V derivatives of a zero outgoing trace vanish. -/
theorem iterate_partialV_zero_on_trace {J : Set ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {u : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hD : ∀ v ∈ J, (u,v) ∈ D)
    (hz : ∀ v ∈ J, f (u,v) = 0) (j : ℕ) :
    ∀ v ∈ J, ((partialV D)^[j] f) (u,v) = 0 := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply']
    by_cases hf : DifferentiableWithinAt ℝ ((partialV D)^[j] f) D (u,v)
    · have hl : HasDerivWithinAt (fun t : ℝ => (u,t)) (0,1) J v :=
        (hasDerivWithinAt_const v J u).prodMk (hasDerivWithinAt_id v J)
      have hd : HasDerivWithinAt (fun t => ((partialV D)^[j] f) (u,t))
          (partialV D ((partialV D)^[j] f) (u,v)) J v :=
        hf.hasFDerivWithinAt.comp_hasDerivWithinAt v hl hD
      have he : EqOn (fun t => ((partialV D)^[j] f) (u,t)) (fun _ => (0 : ℝ)) J := ih
      have hzero := (hasDerivWithinAt_const v J (0 : ℝ)).congr he (ih v hv)
      exact (hd.derivWithin (hJ v hv)).symm.trans (hzero.derivWithin (hJ v hv))
    · simp only [partialV, fderivWithin_zero_of_not_differentiableWithinAt hf,
        zero_apply]

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2056–2058): frozen outgoing jets are the classical within-edge
jets, even when the auxiliary solution exists only on its maximal domain. -/
theorem iterate_partialV_trace {J : Set ℝ} {D : Set (ℝ × ℝ)}
    (hJ : UniqueDiffOn ℝ J) (hD : UniqueDiffOn ℝ D) {u : ℝ}
    (htrace : ∀ v ∈ J, (u,v) ∈ D) (j : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D) :
    ∀ v ∈ J, ((partialV D)^[j] f) (u,v) =
      iteratedDerivWithin j (fun t => f (u,t)) J v := by
  induction j with
  | zero => intro v _; rfl
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    have hg : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1 (by simpa [Nat.add_comm] using hf)
    have hl : HasDerivWithinAt (fun t : ℝ => (u,t)) (0,1) J v :=
      (hasDerivWithinAt_const v J u).prodMk (hasDerivWithinAt_id v J)
    have hd := (hg.differentiableOn one_ne_zero (u,v) (htrace v hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v hl htrace
    have he := ih (hf.of_le (by exact_mod_cast (show j ≤ j+1 by omega)))
    rw [← derivWithin_congr he (he v hv)]
    exact (hd.derivWithin (hJ v hv)).symm

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2046–2052 and canonical choice recorded in the node NOTE):
the source constants can be chosen with the required strict order. -/
theorem bootstrap_exponents (n : ℕ) (hn : 4 ≤ n) :
    1 < 1 + Elem.b0c n ^ 2 / 3 ∧
      1 + Elem.b0c n ^ 2 / 3 < 1 + 2 * Elem.b0c n ^ 2 / 3 ∧
      1 + 2 * Elem.b0c n ^ 2 / 3 < Elem.b0c n ^ 2 + 1 := by
  have hc : 0 < Elem.b0c n ^ 2 := sq_pos_of_pos (Elem.b0Par_c_pos n hn)
  constructor
  · linarith
  constructor <;> linarith

end CriticalCollapse.Bt233
