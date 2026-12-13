module

public import CriticalCollapse.Proofs.LocexJet2.Polynomial

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset LocexLean
open scoped ContDiff

/-- The exact smooth centre trace system of.
This unfrozen helper records the already proved recursions, not additional
hypotheses of the solution theorem; it supports a universal algebraic induction. -/
structure JetSystem extends JetParameters where
  R : ℕ → ℝ → ℝ
  W : ℕ → ℝ → ℝ
  P : ℕ → ℝ → ℝ
  radius_zero : EqOn (R 0) (fun _ => 0) I
  radius_one : EqOn (R 1) (fun _ => 1) I
  lapse_zero : EqOn (W 0) (fun _ => 1) I
  lapse_one : EqOn (W 1) (fun _ => 0) I
  scalar_zero : EqOn (P 0) F I
  scalar_one : EqOn (P 1) (fun _ => 0) I
  radius_rec : ∀ l : ℕ,
    ∀ t ∈ I, R (l+2) t =
      derivWithin (derivWithin (R l) I) I t +
      2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(R i t*W (l-i) t)
  lapse_rec : ∀ l : ℕ,
    ∀ t ∈ I, W (l+2) t =
      -(∑ i ∈ range l, (l.choose i : ℝ)*(W (l-i) t*W (i+2) t)) +
      (∑ i ∈ range (l+1), (l.choose i : ℝ)*
        (W (l-i) t*derivWithin (derivWithin (W i) I) I t +
        W (l-i+1) t*W (i+1) t -
        derivWithin (W (l-i)) I t*derivWithin (W i) I t)) +
      jetProduct (jetProduct (fun i => W i t) (fun i => W i t))
        (jetProduct (fun i => derivWithin (P i) I t)
            (fun i => derivWithin (P i) I t)) l -
      jetProduct (jetProduct (fun i => W i t) (fun i => W i t))
        (jetProduct (fun i => P (i+1) t) (fun i => P (i+1) t)) l +
      2 * |Λ| * jetProduct (jetProduct (fun i => W i t) (fun i => W i t))
        (fun i => W i t) l
  scalar_rec : ∀ l : ℕ,
    ∀ t ∈ I, (l+2 : ℝ)*P (l+2) t =
      (l+1 : ℝ)*derivWithin (derivWithin (P l) I) I t -
      ∑ i ∈ range l, ((l+1).choose i : ℝ)*
        (R (l+1-i) t*(P (i+2) t -
            derivWithin (derivWithin (P i) I) I t) +
        R (l+2-i) t*P (i+1) t -
        derivWithin (R (l+1-i)) I t*derivWithin (P i) I t)

/-- A formula uniform over every smooth trace system, source L.210–215.
The polynomial witness precedes the trace system and has no solution-dependent coefficients. -/
def UniformPolynomial (n : ℕ) (f : JetSystem → ℝ → ℝ) : Prop :=
  ∃ p : JetPolynomial, p.order ≤ n ∧
    ∀ s : JetSystem, EqOn (f s) (p.realize s.toJetParameters) s.I

namespace UniformPolynomial

/-- Graph node LOCEX-JET (L.210–215): universal formulas respect equal centre traces. -/
theorem congr {n : ℕ} {f g : JetSystem → ℝ → ℝ} (hf : UniformPolynomial n f)
    (he : ∀ s : JetSystem, EqOn (g s) (f s) s.I) : UniformPolynomial n g := by
  obtain ⟨p,hp,hf⟩ := hf
  exact ⟨p,hp,fun s t ht => (he s ht).trans (hf s ht)⟩

/-- Graph node LOCEX-JET (L.422–423): a larger derivative allowance preserves a formula. -/
theorem mono {m n : ℕ} {f : JetSystem → ℝ → ℝ} (hf : UniformPolynomial m f)
    (hmn : m ≤ n) : UniformPolynomial n f := by
  obtain ⟨p,hp,hf⟩ := hf
  exact ⟨p,hp.trans hmn,hf⟩

/-- Graph node LOCEX-JET (L.210–215): rational constants are uniform formulas. -/
theorem rat (q : ℚ) (n : ℕ) : UniformPolynomial n (fun _ _ => (q : ℝ)) := by
  refine ⟨.rat q,Nat.zero_le _,?_⟩
  intro s t ht
  rfl

/-- Graph node LOCEX-JET (L.210–215): |Λ| is a uniform parameter. -/
theorem parameter (n : ℕ) : UniformPolynomial n (fun s _ => |s.Λ|) := by
  exact ⟨.parameter,Nat.zero_le _,fun _ _ _ => rfl⟩

/-- Graph node LOCEX-JET (L.210–215): a positive datum derivative is a uniform formula. -/
theorem datum (k : ℕ) : UniformPolynomial (k+1)
    (fun s => iteratedDerivWithin (k+1) s.F s.I) := by
  exact ⟨.datum k,le_rfl,fun _ _ _ => rfl⟩

/-- Graph node LOCEX-JET (L.417–423): uniform rational formulas are closed under addition. -/
theorem add {n : ℕ} {f g : JetSystem → ℝ → ℝ}
    (hf : UniformPolynomial n f) (hg : UniformPolynomial n g) :
    UniformPolynomial n (fun s t => f s t + g s t) := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  exact ⟨.add p q,max_le hp hq,fun s t ht => by
    change f s t + g s t = p.realize s.toJetParameters t + q.realize s.toJetParameters t
    rw [hf s ht,hg s ht]⟩

/-- Graph node LOCEX-JET (L.417–423): uniform rational formulas are closed under products. -/
theorem mul {n : ℕ} {f g : JetSystem → ℝ → ℝ}
    (hf : UniformPolynomial n f) (hg : UniformPolynomial n g) :
    UniformPolynomial n (fun s t => f s t * g s t) := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  exact ⟨.mul p q,max_le hp hq,fun s t ht => by
    change f s t * g s t = p.realize s.toJetParameters t * q.realize s.toJetParameters t
    rw [hf s ht,hg s ht]⟩

/-- Graph node LOCEX-JET (L.417–423): uniform rational formulas are closed under negation. -/
theorem neg {n : ℕ} {f : JetSystem → ℝ → ℝ} (hf : UniformPolynomial n f) :
    UniformPolynomial n (fun s t => -f s t) := by
  simpa using (rat (-1) n).mul hf

/-- Graph node LOCEX-JET (L.417–423): uniform rational formulas are closed under subtraction. -/
theorem sub {n : ℕ} {f g : JetSystem → ℝ → ℝ}
    (hf : UniformPolynomial n f) (hg : UniformPolynomial n g) :
    UniformPolynomial n (fun s t => f s t - g s t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Graph node LOCEX-JET (L.422–423): differentiating a universal formula costs at most
one derivative of the datum, using within-interval derivatives throughout. -/
theorem deriv {n : ℕ} {f : JetSystem → ℝ → ℝ} (hf : UniformPolynomial n f) :
    UniformPolynomial (n+1) (fun s => derivWithin (f s) s.I) := by
  obtain ⟨p,hp,hf⟩ := hf
  refine ⟨p.dt,p.order_dt.trans (Nat.add_le_add_right hp 1),?_⟩
  intro s t ht
  change derivWithin (f s) s.I t = _
  rw [derivWithin_congr (hf s) (hf s ht)]
  exact locexJet_polynomial_deriv p s.toJetParameters ht

/-- Graph node LOCEX-JET (L.398–404,L.417–423): finite sums preserve universal
rational polynomial formulas and their common derivative allowance. -/
theorem sum {α : Type*} (A : Finset α) {n : ℕ} {f : α → JetSystem → ℝ → ℝ}
    (hf : ∀ a ∈ A, UniformPolynomial n (f a)) :
    UniformPolynomial n (fun s t => ∑ a ∈ A, f a s t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using rat 0 n
  | @insert a A ha ih =>
    have h := (hf a (mem_insert_self a A)).add
      (ih (fun b hb => hf b (mem_insert_of_mem hb)))
    simpa only [sum_insert ha] using h

/-- Graph node LOCEX-JET (L.398–404,L.417–423): the binomial product of
uniform jet formulas is itself a uniform rational polynomial. -/
theorem jetProduct {n l : ℕ} {f g : ℕ → JetSystem → ℝ → ℝ}
    (hf : ∀ i ≤ l, UniformPolynomial n (f i))
    (hg : ∀ i ≤ l, UniformPolynomial n (g i)) :
    UniformPolynomial n (fun s t => LocexLean.jetProduct
      (fun i => f i s t) (fun i => g i s t) l) := by
  apply sum
  intro i hi
  have hi' := mem_range.mp hi
  exact (rat (l.choose i) n).mul ((hf (l-i) (by omega)).mul (hg i (by omega)))

end UniformPolynomial

end CriticalCollapse.LocexJet2
