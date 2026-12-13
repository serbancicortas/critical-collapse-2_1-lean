module

public import CriticalCollapse.Proofs.LocexLean.JetLapseTrace

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean
open scoped ContDiff

/-- Rational differential-polynomial expressions for. `datum k` denotes F^(k+1), so the undifferentiated F is excluded. -/
inductive JetPolynomial where
  | rat : ℚ → JetPolynomial
  | parameter : JetPolynomial
  | datum : ℕ → JetPolynomial
  | add : JetPolynomial → JetPolynomial → JetPolynomial
  | mul : JetPolynomial → JetPolynomial → JetPolynomial

namespace JetPolynomial

/-- The highest derivative of F appearing in an expression, source L.422–423. -/
def order : JetPolynomial → ℕ
  | .rat _ => 0
  | .parameter => 0
  | .datum k => k+1
  | .add p q => max p.order q.order
  | .mul p q => max p.order q.order

/-- Evaluation of a universal rational polynomial at |Λ| and the positive datum jets. -/
noncomputable def eval (L : ℝ) (J : ℕ → ℝ) : JetPolynomial → ℝ
  | .rat q => q
  | .parameter => L
  | .datum k => J k
  | .add p q => p.eval L J + q.eval L J
  | .mul p q => p.eval L J * q.eval L J

/-- Formal temporal differentiation, source L.422–423: constants and |Λ| have
zero derivative, and the derivative of F^(k+1) is F^(k+2). -/
def dt : JetPolynomial → JetPolynomial
  | .rat _ => .rat 0
  | .parameter => .rat 0
  | .datum k => .datum (k+1)
  | .add p q => .add p.dt q.dt
  | .mul p q => .add (.mul p.dt q) (.mul p q.dt)

/-- Graph node LOCEX-JET: differentiating a
rational differential polynomial raises its datum derivative bound by at most one. -/
theorem order_dt (p : JetPolynomial) : p.dt.order ≤ p.order+1 := by
  induction p with
  | rat q => simp [dt,order]
  | parameter => simp [dt,order]
  | datum k => simp [dt,order]
  | add p q hp hq => simp only [dt,order,max_le_iff]; omega
  | mul p q hp hq => simp only [dt,order,max_le_iff]; omega

/-- The actual multivariate polynomial over ℚ represented by an expression.
Variable 0 is |Λ|, and variable k+1 is F^(k+1), source L.210–215. -/
noncomputable def toMvPolynomial : JetPolynomial → MvPolynomial ℕ ℚ
  | .rat q => MvPolynomial.C q
  | .parameter => MvPolynomial.X 0
  | .datum k => MvPolynomial.X (k+1)
  | .add p q => p.toMvPolynomial + q.toMvPolynomial
  | .mul p q => p.toMvPolynomial * q.toMvPolynomial

/-- Graph node LOCEX-JET: the expression evaluator
is evaluation of an actual rational multivariate polynomial. -/
theorem eval_toMvPolynomial (p : JetPolynomial) (L : ℝ) (J : ℕ → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun k => if k = 0 then L else J (k-1))
      p.toMvPolynomial = p.eval L J := by
  induction p with
  | rat q => simp [toMvPolynomial,eval]
  | parameter => simp [toMvPolynomial,eval]
  | datum k => simp [toMvPolynomial,eval]
  | add p q hp hq => simp [toMvPolynomial,eval,hp,hq]
  | mul p q hp hq => simp [toMvPolynomial,eval,hp,hq]

/-- Graph node LOCEX-JET: no variable for a
derivative of F above the expression's order occurs in its rational polynomial. -/
theorem vars_le_order (p : JetPolynomial) :
    ∀ k ∈ p.toMvPolynomial.vars, k ≤ p.order := by
  induction p with
  | rat q => simp [toMvPolynomial]
  | parameter => intro k hk; simpa [toMvPolynomial,order] using hk
  | datum n =>
    intro k hk
    have he : k = n+1 := by simpa [toMvPolynomial] using hk
    simp [he,order]
  | add p q hp hq =>
    intro k hk
    have hk' := MvPolynomial.vars_add_subset p.toMvPolynomial q.toMvPolynomial hk
    rcases mem_union.mp hk' with hk' | hk'
    · exact (hp k hk').trans (Nat.le_max_left _ _)
    · exact (hq k hk').trans (Nat.le_max_right _ _)
  | mul p q hp hq =>
    intro k hk
    have hk' := MvPolynomial.vars_mul p.toMvPolynomial q.toMvPolynomial hk
    rcases mem_union.mp hk' with hk' | hk'
    · exact (hp k hk').trans (Nat.le_max_left _ _)
    · exact (hq k hk').trans (Nat.le_max_right _ _)

end JetPolynomial

/-- Smooth centre datum parameters. Smoothness and
all temporal derivatives are within the centre interval. -/
structure JetParameters where
  Λ : ℝ
  I : Set ℝ
  F : ℝ → ℝ
  unique_interval : UniqueDiffOn ℝ I
  datum_smooth : ContDiffOn ℝ ∞ F I

/-- Evaluate a universal polynomial on a smooth centre datum, source L.210–215. -/
noncomputable def JetPolynomial.realize (p : JetPolynomial) (s : JetParameters) (t : ℝ) : ℝ :=
  p.eval |s.Λ| (fun k => iteratedDerivWithin (k+1) s.F s.I t)

/-- Graph node LOCEX-JET: formal
polynomial differentiation agrees with actual within-interval differentiation. -/
theorem locexJet_polynomial_hasDeriv (p : JetPolynomial) (s : JetParameters)
    {t : ℝ} (ht : t ∈ s.I) :
    HasDerivWithinAt (p.realize s) (p.dt.realize s t) s.I t := by
  induction p with
  | rat q =>
    change HasDerivWithinAt (fun _ : ℝ => (q : ℝ)) ((0 : ℚ) : ℝ) s.I t
    simpa only [Rat.cast_zero] using hasDerivWithinAt_const t s.I (q : ℝ)
  | parameter =>
    change HasDerivWithinAt (fun _ : ℝ => |s.Λ|) ((0 : ℚ) : ℝ) s.I t
    simpa only [Rat.cast_zero] using hasDerivWithinAt_const t s.I |s.Λ|
  | datum k =>
    have hf : ContDiffOn ℝ (k+2 : ℕ) s.F s.I := s.datum_smooth.of_le (by simp)
    have hd := (hf.differentiableOn_iteratedDerivWithin
      (m := k+1) (by exact_mod_cast Nat.lt_succ_self (k+1))
        s.unique_interval t ht).hasDerivWithinAt
    change HasDerivWithinAt (iteratedDerivWithin (k+1) s.F s.I)
      (iteratedDerivWithin (k+1+1) s.F s.I t) s.I t
    convert hd using 1
    exact congrFun (iteratedDerivWithin_succ (n := k+1) (f := s.F) (s := s.I)) t
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

/-- Graph node LOCEX-JET: actual derivatives of
polynomial formulas are represented by their universal formal derivatives. -/
theorem locexJet_polynomial_deriv (p : JetPolynomial) (s : JetParameters) :
    EqOn (derivWithin (p.realize s) s.I) (p.dt.realize s) s.I := by
  intro t ht
  exact (locexJet_polynomial_hasDeriv p s ht).derivWithin (s.unique_interval t ht)

end CriticalCollapse.LocexJet2
