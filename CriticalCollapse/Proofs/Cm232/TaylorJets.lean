module

public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024–2031): every normal derivative of the Taylor part is the shifted
Taylor polynomial, with the exact factorials of the source. -/
theorem taylorVPart_shifted (k : ℕ) (c : ℕ → ℝ → ℝ) {n : ℕ}
    (hn : n ≤ k) (p : ℝ × ℝ) :
    Ren227.taylorVPart k c n p =
      ∑ j ∈ Finset.range (k-n+1), c (n+j) p.1 * p.2^j / (j.factorial : ℝ) := by
  rw [Ren227.taylorVPart_eq, P52gData.iteratedTaylor_formula]
  have hk : k+1 = n+(k-n+1) := by omega
  rw [hk, Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range n,
      c j p.1 * (j.descFactorial n : ℝ) * p.2^(j-n) / (j.factorial : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hj)]
    simp
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hs : n+j-n = j := by omega
  have hfac : (j.factorial : ℝ) * ((n+j).descFactorial n : ℝ) =
      ((n+j).factorial : ℝ) := by
    have hh := Nat.factorial_mul_descFactorial (show n ≤ n+j by omega)
    rw [hs] at hh
    exact_mod_cast hh
  have hd : ((n+j).descFactorial n : ℝ) / ((n+j).factorial : ℝ) =
      1 / (j.factorial : ℝ) := by
    apply (div_eq_div_iff (by positivity : ((n+j).factorial : ℝ) ≠ 0)
      (by positivity : (j.factorial : ℝ) ≠ 0)).mpr
    simpa only [mul_one, mul_comm] using hfac
  rw [hs]
  calc
    _ = c (n+j) p.1 * p.2^j *
        (((n+j).descFactorial n : ℝ) / ((n+j).factorial : ℝ)) := by ring
    _ = _ := by rw [hd]; ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024): all frozen normal jets of the Taylor part have their expected
values, using only one u derivative of each source coefficient. -/
theorem taylor_normal {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hDI : D ⊆ I ×ˢ (univ : Set ℝ)) (hD : UniqueDiffOn ℝ D)
    (k : ℕ) (c : ℕ → ℝ → ℝ) (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I)
    (n : ℕ) : EqOn ((partialV D)^[n] (Ren227.taylorVPart k c 0))
      (Ren227.taylorVPart k c n) D := by
  induction n with
  | zero => intro p hp; rfl
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Calc.partialV_congr ih hp,
      Ren227.partialV_taylorVPart hDI hD k c hc n hp]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024–2031): the tangential derivative of a differentiated Taylor part
is the Taylor polynomial of the tangential derivatives of its coefficients. -/
theorem taylor_hasDeriv_u {I : Set ℝ} (_hI : UniqueDiffOn ℝ I)
    (k : ℕ) (c : ℕ → ℝ → ℝ) (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I)
    (n : ℕ) {p : ℝ × ℝ} (hp : p.1 ∈ I) :
    HasDerivWithinAt (fun u => Ren227.taylorVPart k c n (u,p.2))
      (Ren227.taylorVPart k (fun j u => derivWithin (c j) I u) n p) I p.1 := by
  unfold Ren227.taylorVPart
  apply HasDerivWithinAt.fun_sum
  intro j hj
  have hle : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  simpa only using ((hc j hle p.1 hp).hasDerivWithinAt).mul_const
    (iteratedDeriv n (fun V : ℝ => V^j / (j.factorial : ℝ)) p.2)

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024–2031): the classical mixed normal jets of the Taylor polynomial
are explicit even at the top normal order. -/
theorem taylor_mixed {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) (k : ℕ) (c : ℕ → ℝ → ℝ)
    (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    mixedV I (I ×ˢ J) n (Ren227.taylorVPart k c 0) p =
      Ren227.taylorVPart k (fun j u => derivWithin (c j) I u) n p := by
  have hn := taylor_normal (fun q hq => ⟨hq.1,mem_univ _⟩) hD k c hc n
  unfold mixedV
  have he : EqOn (fun u => ((partialV (I ×ˢ J))^[n] (Ren227.taylorVPart k c 0)) (u,p.2))
      (fun u => Ren227.taylorVPart k c n (u,p.2)) I := fun u hu => hn ⟨hu,hp.2⟩
  rw [derivWithin_congr he (he hp.1)]
  exact (taylor_hasDeriv_u hI k c hc n hp.1).derivWithin (hI p.1 hp.1)

end CriticalCollapse.Cm232
