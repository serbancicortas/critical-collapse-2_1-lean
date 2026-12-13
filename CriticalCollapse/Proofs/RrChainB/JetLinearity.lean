module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2): equality on the source
domain is preserved by any number of frozen u derivatives. -/
theorem iterate_partialU_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (i : ℕ) : EqOn ((partialU D)^[i] f) ((partialU D)^[i] g) D := by
  induction i with
  | zero => exact h
  | succ i hi =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact partialU_congr hi hp

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2): equality on the source
domain is preserved by any number of frozen v derivatives. -/
theorem iterate_partialV_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (i : ℕ) : EqOn ((partialV D)^[i] f) ((partialV D)^[i] g) D := by
  induction i with
  | zero => exact h
  | succ i hi =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact partialV_congr hi hp

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2): every source mixed jet
through the available finite regularity is linear under scalar subtraction
and constant multiplication. No extension beyond the closed domain is used. -/
theorem mixedJet_sub_constMul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    (k : ℝ) (i j : ℕ) (hij : i+j ≤ n) :
    ∀ p ∈ D,
      (partialU D)^[i] ((partialV D)^[j] (fun q => f q-k*g q)) p =
        (partialU D)^[i] ((partialV D)^[j] f) p-
          k*(partialU D)^[i] ((partialV D)^[j] g) p := by
  induction n generalizing f g i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i; subst j
    intro p hp
    rfl
  | succ n ih =>
    have df := hf.differentiableOn (by simp)
    have dg := hg.differentiableOn (by simp)
    cases j with
    | zero =>
      cases i with
      | zero => intro p hp; rfl
      | succ i =>
        have hlin : EqOn (partialU D (fun q => f q-k*g q))
            (fun q => partialU D f q-k*partialU D g q) D := by
          intro q hq
          rw [partialU_sub (hD q hq) (df q hq) ((dg q hq).const_mul k),
            GT03.partialU_const_mul k (hD q hq) (dg q hq)]
        have hfu : ContDiffOn ℝ n (partialU D f) D :=
          contDiffOn_partialU (n := n) (hf.of_le (by simp)) hD
        have hgu : ContDiffOn ℝ n (partialU D g) D :=
          contDiffOn_partialU (n := n) (hg.of_le (by simp)) hD
        intro p hp
        simp only [Function.iterate_zero_apply,Function.iterate_succ_apply]
        rw [iterate_partialU_congr hlin i hp]
        exact ih hfu hgu i 0 (by omega) p hp
    | succ j =>
      have hlin : EqOn (partialV D (fun q => f q-k*g q))
          (fun q => partialV D f q-k*partialV D g q) D := by
        intro q hq
        rw [partialV_sub (hD q hq) (df q hq) ((dg q hq).const_mul k),
          GT03.partialV_const_mul k (hD q hq) (dg q hq)]
      have hfv : ContDiffOn ℝ n (partialV D f) D :=
        contDiffOn_partialV (n := n) (hf.of_le (by simp)) hD
      have hgv : ContDiffOn ℝ n (partialV D g) D :=
        contDiffOn_partialV (n := n) (hg.of_le (by simp)) hD
      intro p hp
      simp only [Function.iterate_succ_apply]
      rw [iterate_partialU_congr (iterate_partialV_congr hlin j) i hp]
      exact ih hfv hgv i j (by omega) p hp

end CriticalCollapse.RrChainB
