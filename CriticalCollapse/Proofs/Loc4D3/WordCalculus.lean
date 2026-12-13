module

public import CriticalCollapse.Proofs.Loc4D2.NormBridge
public import CriticalCollapse.Proofs.Loc4b.D1Third

@[expose] public section

namespace CriticalCollapse.Loc4D3

open Set Abel Loc4 Loc4b _root_.CriticalCollapse.Inv

/-- Graph node LOC4-D: remove the innermost
coordinate derivative of an exact-order coordinate word. -/
theorem fieldPartial_succ_right {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D)
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin (n + 1) → Fin 2) :
    fieldPartial (n + 1) D f p d =
      fieldPartial n D (dirD D (coordDir (d (Fin.last n))) f) p (Fin.init d) := by
  unfold fieldPartial dirD
  rw [iteratedFDerivWithin_succ_apply_right hs hp]
  rw [iteratedFDerivWithin_clm_apply_const_apply hs
    (hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)) le_rfl hp]
  rfl

/-- Graph node LOC4-D: append an innermost t
partial to a coordinate word. -/
theorem fieldPartial_partialV {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D)
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin n → Fin 2) :
    fieldPartial n D (partialV D f) p d =
      fieldPartial (n + 1) D f p (Fin.snoc d 1) := by
  rw [partialV_eq_dirD]
  simpa [coordDir] using
    (fieldPartial_succ_right hs hf hp (Fin.snoc d 1)).symm

/-- Graph node LOC4-D: exact-order derivatives of a
C^k function on a compact set form a bounded set. -/
theorem bddAbove_fieldOrderSet {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hs : UniqueDiffOn ℝ D) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) : BddAbove (fieldOrderSet k D f) := by
  have hc := hf.continuousOn_iteratedFDerivWithin le_rfl hs
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hc
  refine ⟨M, ?_⟩
  rintro z ⟨d, p, hp, rfl⟩
  have hd : ∀ i : Fin k, ‖coordDir (d i)‖ ≤ (1 : ℝ) := by
    intro i
    unfold coordDir
    split <;> norm_num
  calc |fieldPartial k D f p d| = ‖iteratedFDerivWithin ℝ k f D p (fun i => coordDir (d i))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDerivWithin ℝ k f D p‖ * ∏ i, ‖coordDir (d i)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDerivWithin ℝ k f D p‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hd i)
    _ ≤ M := by simpa using hM p hp

/-- Graph node LOC4-D: a coordinate partial is bounded
by the exact-order source seminorm, with boundedness derived from regularity. -/
theorem abs_fieldPartial_le_orderNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hs : UniqueDiffOn ℝ D) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin k → Fin 2) :
    |fieldPartial k D f p d| ≤ fieldOrderNorm k D f := by
  exact le_csSup (bddAbove_fieldOrderSet hD hs hf) ⟨d, p, hp, rfl⟩

/-- Graph node LOC4-D: the constant t word agrees
with iteration of the frozen within-triangle t derivative. -/
theorem fieldPartial_t {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    fieldPartial n D f p (fun _ => 1) = (partialV D)^[n] f p := by
  induction n generalizing f with
  | zero => simp [fieldPartial]
  | succ n ih =>
    rw [fieldPartial_succ_right hs hf hp]
    change fieldPartial n D (partialV D f) p (fun _ => 1) = _
    have hh : ContDiffOn ℝ n (partialV D f) D := contDiffOn_dirD (e := (0, 1)) hs hf
    rw [ih hh]
    rw [Function.iterate_succ_apply]

/-- Graph node LOC4-D: agreement of functions
on the closed domain implies agreement of their coordinate words. -/
theorem fieldPartial_congr_on {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hfg : EqOn f g D) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin n → Fin 2) :
    fieldPartial n D f p d = fieldPartial n D g p d := by
  unfold fieldPartial
  rw [iteratedFDerivWithin_congr hfg hp]

/-- Graph node LOC4-D: exact-order coordinate words
are additive on functions with the required regularity. -/
theorem fieldPartial_add {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) {n : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin n → Fin 2) :
    fieldPartial n D (fun q => f q + g q) p d =
      fieldPartial n D f p d + fieldPartial n D g p d := by
  exact congrArg (fun M => M (fun i => coordDir (d i)))
    (fun_iteratedFDerivWithin_add_apply (hf p hp) (hg p hp) hs hp)

/-- Graph node LOC4-D: real scalar multiplication
commutes with exact-order coordinate words. -/
theorem fieldPartial_const_mul {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) {n : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (c : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ D) (d : Fin n → Fin 2) :
    fieldPartial n D (fun q => c * f q) p d = c * fieldPartial n D f p d := by
  exact congrArg (fun M => M (fun i => coordDir (d i)))
    (iteratedFDerivWithin_const_smul_apply (a := c) (hf p hp) hs hp)

/-- The number of rho directions in a coordinate word, corresponding
to a in (the other directions are t). -/
def rhoCount {n : ℕ} (d : Fin n → Fin 2) : ℕ :=
  ∑ i, if d i = 0 then 1 else 0

/-- Graph node LOC4-D: count the final direction. -/
theorem rhoCount_succ {n : ℕ} (d : Fin (n + 1) → Fin 2) :
    rhoCount d = rhoCount (Fin.init d) + if d (Fin.last n) = 0 then 1 else 0 := by
  exact Fin.sum_univ_castSucc _

/-- Graph node LOC4-D: the constant rho word agrees
with iteration of the frozen within-domain rho derivative. -/
theorem fieldPartial_rho {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    fieldPartial n D f p (fun _ => 0) = (partialU D)^[n] f p := by
  induction n generalizing f with
  | zero => simp [fieldPartial]
  | succ n ih =>
    rw [fieldPartial_succ_right hs hf hp]
    change fieldPartial n D (partialU D f) p (fun _ => 0) = _
    have hh : ContDiffOn ℝ n (partialU D f) D := contDiffOn_dirD (e := (1, 0)) hs hf
    rw [ih hh, Function.iterate_succ_apply]

/-- Graph node LOC4-D: each canonical mixed derivative
is an exact-order coordinate word with precisely a rho directions. -/
theorem mixed_word {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (a b : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (a + b : ℕ) f D) :
    ∃ d : Fin (a + b) → Fin 2, rhoCount d = a ∧
      EqOn (fun p => fieldPartial (a + b) D f p d)
        ((partialU D)^[a] ((partialV D)^[b] f)) D := by
  induction b generalizing f with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [rhoCount]
    · intro p hp
      exact fieldPartial_rho hs a hf hp
  | succ b ih =>
    have hV : ContDiffOn ℝ (a + b : ℕ) (partialV D f) D :=
      contDiffOn_dirD (e := (0, 1)) hs hf
    obtain ⟨d, hd, heq⟩ := ih hV
    refine ⟨Fin.snoc d 1, ?_, ?_⟩
    · simpa [rhoCount_succ] using hd
    · intro p hp
      rw [Function.iterate_succ_apply]
      exact (fieldPartial_partialV hs hf hp d).symm.trans (heq hp)

/-- Graph node LOC4-D: a word has at most its length
many rho directions. -/
theorem rhoCount_le {n : ℕ} (d : Fin n → Fin 2) : rhoCount d ≤ n := by
  calc rhoCount d ≤ ∑ _i : Fin n, 1 := by
         apply Finset.sum_le_sum
         intro i hi
         split <;> omega
    _ = n := by simp

end CriticalCollapse.Loc4D3
