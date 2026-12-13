module

public import CriticalCollapse.Proofs.LocexJet2.Representation

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean
open UniformPolynomial

/-- Graph node LOCEX-JET: the derivative
of the exceptional zeroth scalar jet is represented by F′, without an F variable. -/
theorem locexJet_scalar_zero_deriv :
    UniformPolynomial 1 (fun s => derivWithin (s.P 0) s.I) := by
  apply (UniformPolynomial.datum 0).congr
  intro s t ht
  rw [derivWithin_congr s.scalar_zero (s.scalar_zero ht)]
  simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]

/-- Graph node LOCEX-JET: a first scalar trace
derivative has a universal formula even when the scalar trace is the exceptional F. -/
theorem locexJet_scalar_deriv_formula (i : ℕ)
    (hi : 0 < i → UniformPolynomial i (fun s => s.P i)) :
    UniformPolynomial (i+1) (fun s => derivWithin (s.P i) s.I) := by
  by_cases hz : i = 0
  · subst i; exact locexJet_scalar_zero_deriv
  · exact (hi (Nat.pos_of_ne_zero hz)).deriv

/-- Graph node LOCEX-JET: two temporal scalar
derivatives cost at most two datum derivatives, including the exceptional zeroth jet. -/
theorem locexJet_scalar_second_formula (i : ℕ)
    (hi : 0 < i → UniformPolynomial i (fun s => s.P i)) :
    UniformPolynomial (i+2) (fun s => derivWithin (derivWithin (s.P i) s.I) s.I) :=
  (locexJet_scalar_deriv_formula i hi).deriv

/-- Graph node LOCEX-JET, J-det:
simultaneous induction constructs universal rational polynomials for all three
centre jets. At order n only F′ through F^(n) are used; scalar order zero is excluded. -/
theorem locexJet_universal_polynomials (n : ℕ) :
    UniformPolynomial n (fun s => s.R n) ∧
    UniformPolynomial n (fun s => s.W n) ∧
    (0 < n → UniformPolynomial n (fun s => s.P n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨(rat 0 0).congr (fun s => by simpa using s.radius_zero),
        (rat 1 0).congr (fun s => by simpa using s.lapse_zero),fun hn => by omega⟩
    rcases n with _ | l
    · exact ⟨(rat 1 1).congr (fun s => by simpa using s.radius_one),
        (rat 0 1).congr (fun s => by simpa using s.lapse_one),
        fun _ => (rat 0 1).congr (fun s => by simpa using s.scalar_one)⟩
    have hR : ∀ j < l+2, UniformPolynomial j (fun s => s.R j) :=
      fun j hj => (ih j hj).1
    have hW : ∀ j < l+2, UniformPolynomial j (fun s => s.W j) :=
      fun j hj => (ih j hj).2.1
    have hP : ∀ j < l+2, 0 < j → UniformPolynomial j (fun s => s.P j) :=
      fun j hj => (ih j hj).2.2
    have hPt : ∀ j ≤ l, UniformPolynomial (l+2) (fun s => derivWithin (s.P j) s.I) := by
      intro j hj
      exact (locexJet_scalar_deriv_formula j (hP j (by omega))).mono (by omega)
    have hPtt : ∀ j ≤ l, UniformPolynomial (l+2)
        (fun s => derivWithin (derivWithin (s.P j) s.I) s.I) := by
      intro j hj
      exact (locexJet_scalar_second_formula j (hP j (by omega))).mono (by omega)
    have hRlow : ∀ j < l+2, UniformPolynomial (l+2) (fun s => s.R j) :=
      fun j hj => (hR j hj).mono (by omega)
    have hWlow : ∀ j < l+2, UniformPolynomial (l+2) (fun s => s.W j) :=
      fun j hj => (hW j hj).mono (by omega)
    have hPlow : ∀ j < l+2, 0 < j → UniformPolynomial (l+2) (fun s => s.P j) :=
      fun j hj hp => (hP j hj hp).mono (by omega)
    have hRn : UniformPolynomial (l+2) (fun s => s.R (l+2)) := by
      have hD := (hR l (by omega)).deriv.deriv
      have hS : UniformPolynomial (l+2) (fun s t =>
          ∑ i ∈ range (l+1), (l.choose i : ℝ)*(s.R i t*s.W (l-i) t)) := by
        apply UniformPolynomial.sum
        intro i hi
        have hi' := mem_range.mp hi
        exact (rat (l.choose i) (l+2)).mul
          ((hRlow i (by omega)).mul (hWlow (l-i) (by omega)))
      exact (hD.add (((rat 2 (l+2)).mul (parameter (l+2))).mul hS)).congr
        (fun s => s.radius_rec l)
    have hWn : UniformPolynomial (l+2) (fun s => s.W (l+2)) := by
      have hA : UniformPolynomial (l+2) (fun s t =>
          ∑ i ∈ range l, (l.choose i : ℝ)*(s.W (l-i) t*s.W (i+2) t)) := by
        apply UniformPolynomial.sum
        intro i hi
        have hi' := mem_range.mp hi
        exact (rat (l.choose i) (l+2)).mul
          ((hWlow (l-i) (by omega)).mul (hWlow (i+2) (by omega)))
      have hB : UniformPolynomial (l+2) (fun s t =>
          ∑ i ∈ range (l+1), (l.choose i : ℝ)*
            (s.W (l-i) t*derivWithin (derivWithin (s.W i) s.I) s.I t +
              s.W (l-i+1) t*s.W (i+1) t -
              derivWithin (s.W (l-i)) s.I t*derivWithin (s.W i) s.I t)) := by
        apply UniformPolynomial.sum
        intro i hi
        have hi' := mem_range.mp hi
        have hD := ((hW i (by omega)).deriv.deriv).mono (show i+2 ≤ l+2 by omega)
        have hL := ((hW (l-i) (by omega)).deriv).mono (show l-i+1 ≤ l+2 by omega)
        have hT := ((hW i (by omega)).deriv).mono (show i+1 ≤ l+2 by omega)
        exact (rat (l.choose i) (l+2)).mul
          ((((hWlow (l-i) (by omega)).mul hD).add
            ((hWlow (l-i+1) (by omega)).mul (hWlow (i+1) (by omega)))).sub (hL.mul hT))
      have hWW : ∀ k ≤ l, UniformPolynomial (l+2) (fun s t =>
          LocexLean.jetProduct (fun i => s.W i t) (fun i => s.W i t) k) := by
        intro k hk
        exact UniformPolynomial.jetProduct
          (fun i hi => hWlow i (by omega)) (fun i hi => hWlow i (by omega))
      have hTT : ∀ k ≤ l, UniformPolynomial (l+2) (fun s t =>
          LocexLean.jetProduct (fun i => derivWithin (s.P i) s.I t)
            (fun i => derivWithin (s.P i) s.I t) k) := by
        intro k hk
        exact UniformPolynomial.jetProduct
          (fun i hi => hPt i (by omega)) (fun i hi => hPt i (by omega))
      have hPP : ∀ k ≤ l, UniformPolynomial (l+2) (fun s t =>
          LocexLean.jetProduct (fun i => s.P (i+1) t) (fun i => s.P (i+1) t) k) := by
        intro k hk
        exact UniformPolynomial.jetProduct
          (fun i hi => hPlow (i+1) (by omega) (by omega))
          (fun i hi => hPlow (i+1) (by omega) (by omega))
      have hQuadT := UniformPolynomial.jetProduct hWW hTT
      have hQuadR := UniformPolynomial.jetProduct hWW hPP
      have hCubic := UniformPolynomial.jetProduct hWW (fun i hi => hWlow i (by omega))
      exact ((((hA.neg.add hB).add hQuadT).sub hQuadR).add
        (((rat 2 (l+2)).mul (parameter (l+2))).mul hCubic)).congr
        (fun s => s.lapse_rec l)
    have hRall : ∀ j ≤ l+2, UniformPolynomial (l+2) (fun s => s.R j) := by
      intro j hj
      by_cases he : j = l+2
      · subst j; exact hRn
      · exact hRlow j (by omega)
    have hPn : UniformPolynomial (l+2) (fun s => s.P (l+2)) := by
      have hS : UniformPolynomial (l+2) (fun s t =>
          ∑ i ∈ range l, ((l+1).choose i : ℝ)*
            (s.R (l+1-i) t*(s.P (i+2) t -
                derivWithin (derivWithin (s.P i) s.I) s.I t) +
              s.R (l+2-i) t*s.P (i+1) t -
              derivWithin (s.R (l+1-i)) s.I t*derivWithin (s.P i) s.I t)) := by
        apply UniformPolynomial.sum
        intro i hi
        have hi' := mem_range.mp hi
        have hRt := ((hR (l+1-i) (by omega)).deriv).mono (show l+1-i+1 ≤ l+2 by omega)
        exact (rat ((l+1).choose i) (l+2)).mul
          ((((hRall (l+1-i) (by omega)).mul
              ((hPlow (i+2) (by omega) (by omega)).sub (hPtt i (by omega)))).add
            ((hRall (l+2-i) (by omega)).mul (hPlow (i+1) (by omega) (by omega)))).sub
            (hRt.mul (hPt i (by omega))))
      have hD := (rat (l+1) (l+2)).mul (hPtt l le_rfl)
      have h := (rat (1 / (l+2 : ℚ)) (l+2)).mul (hD.sub hS)
      apply h.congr
      intro s t ht
      have hs := s.scalar_rec l t ht
      have hne : (l+2 : ℝ) ≠ 0 := by positivity
      push_cast
      rw [← hs]
      field_simp
    exact ⟨hRn,hWn,fun _ => hPn⟩

end CriticalCollapse.LocexJet2
