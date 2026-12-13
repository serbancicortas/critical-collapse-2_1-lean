module

public import CriticalCollapse.Proofs.Bnc04b.RadiusJets
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Ren227
open Set
open scoped ContDiff

/-- Source main-2026-12-04.tex L1996–1998: the order-k Taylor part,
with its j-th V derivative. The coefficients depend only on u. -/
noncomputable def taylorVPart (k : ℕ) (c : ℕ → ℝ → ℝ) (j : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), c i p.1 *
    iteratedDeriv j (fun V : ℝ => V ^ i / (i.factorial : ℝ)) p.2

/-- Source main-2026-12-04.tex L1996–1998: the renormalized scalar
field, with the background coefficients taken within its domain. -/
noncomputable def renormalizedScalarField (k : ℕ) (B : Set (ℝ × ℝ))
    (φ φa : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φa p - Ode.taylorPoly k (fun i => ((partialV B)^[i] φ) (p.1,0)) p.2

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–1998): the separated Taylor expression is the ordinary derivative
of the source polynomial on each fixed-u slice. -/
theorem taylorVPart_eq (k : ℕ) (c : ℕ → ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) :
    taylorVPart k c j p = iteratedDeriv j (Ode.taylorPoly k (fun i => c i p.1)) p.2 := by
  unfold taylorVPart Ode.taylorPoly
  have he : (fun V : ℝ => ∑ i ∈ Finset.range (k+1), c i p.1 * V^i / (i.factorial : ℝ)) =
      fun V => ∑ i ∈ Finset.range (k+1), c i p.1 * (V^i / (i.factorial : ℝ)) := by
    funext V
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, iteratedDeriv_fun_sum (fun i hi => by fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  exact (iteratedDeriv_const_mul_field (c i p.1) _).symm

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L2000–2003): the j-th derivative of the Taylor part at V=0 is its j-th
coefficient, for every j through k. -/
theorem taylorVPart_zero (k : ℕ) (c : ℕ → ℝ → ℝ) {j : ℕ} (hj : j ≤ k) (u : ℝ) :
    taylorVPart k c j (u,0) = c j u := by
  rw [taylorVPart_eq]
  have h := Bnc04b.auxiliaryVanishingJets_taylorInitial uniqueDiffOn_univ
    (mem_univ 0) k (fun i => c i u) hj
  simpa only [iteratedDerivWithin_univ] using h

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–2003): a separated product has the expected frozen V derivative.
Only within-I differentiability of the u coefficient is used. -/
theorem separated_hasFDerivWithinAt {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hDI : D ⊆ I ×ˢ (univ : Set ℝ)) {c q : ℝ → ℝ} {p : ℝ × ℝ}
    (hc : DifferentiableWithinAt ℝ c I p.1) (hq : DifferentiableAt ℝ q p.2) :
    HasFDerivWithinAt (fun x : ℝ × ℝ => c x.1 * q x.2)
      (q p.2 • ((fderivWithin ℝ c I p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
       c p.1 • ((fderiv ℝ q p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) D p := by
  simpa only [Function.comp_def, Pi.mul_def, add_comm] using (hc.hasFDerivWithinAt.comp p hasFDerivWithinAt_fst
    (fun x hx => (hDI hx).1)).mul
    (hq.hasFDerivAt.comp_hasFDerivWithinAt p hasFDerivWithinAt_snd)

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–2003): all normal derivatives of the Taylor part exist within D.
No higher tangential regularity of its top coefficient is assumed. -/
theorem taylorVPart_differentiable {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hDI : D ⊆ I ×ˢ (univ : Set ℝ)) (k : ℕ) (c : ℕ → ℝ → ℝ)
    (hc : ∀ i ≤ k, DifferentiableOn ℝ (c i) I) (j : ℕ) :
    DifferentiableOn ℝ (taylorVPart k c j) D := by
  intro p hp
  apply DifferentiableWithinAt.fun_sum
  intro i hi
  have hpoly : ContDiff ℝ ∞ (fun V : ℝ => V^i / (i.factorial : ℝ)) := by fun_prop
  have hd := hpoly.differentiable_iteratedDeriv j (by exact_mod_cast (WithTop.coe_lt_top j))
  exact (separated_hasFDerivWithinAt hDI (hc i (by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi) p.1 (hDI hp).1)
    (hd p.2)).differentiableWithinAt

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–2003): one frozen V derivative advances the Taylor derivative order. -/
theorem partialV_taylorVPart {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hDI : D ⊆ I ×ˢ (univ : Set ℝ)) (hD : UniqueDiffOn ℝ D)
    (k : ℕ) (c : ℕ → ℝ → ℝ) (hc : ∀ i ≤ k, DifferentiableOn ℝ (c i) I)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (taylorVPart k c j) p = taylorVPart k c (j+1) p := by
  let q := fun i => iteratedDeriv j (fun V : ℝ => V^i / (i.factorial : ℝ))
  have hq (i : ℕ) : Differentiable ℝ (q i) := by
    have hpoly : ContDiff ℝ ∞ (fun V : ℝ => V^i / (i.factorial : ℝ)) := by fun_prop
    exact hpoly.differentiable_iteratedDeriv j (by exact_mod_cast (WithTop.coe_lt_top j))
  have ht (i : ℕ) (hi : i ∈ Finset.range (k+1)) :=
    separated_hasFDerivWithinAt hDI
      (hc i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi) p.1 (hDI hp).1)
      (hq i p.2)
  have hs := HasFDerivWithinAt.fun_sum ht
  change partialV D (fun y => ∑ i ∈ Finset.range (k+1), c i y.1 * q i y.2) p = _
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hs (hD p hp)]
  simp only [taylorVPart, iteratedDeriv_succ, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [q, fderiv_eq_smul_deriv]

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–2003): subtracting the Taylor part subtracts its normal derivatives,
on any solution domain D contained in the u interval. -/
theorem iterate_partialV_sub_taylor {I : Set ℝ} {D : Set (ℝ × ℝ)}
    (hDI : D ⊆ I ×ˢ (univ : Set ℝ)) (hD : UniqueDiffOn ℝ D)
    {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D)
    (c : ℕ → ℝ → ℝ) (hc : ∀ i ≤ k, DifferentiableOn ℝ (c i) I)
    {j : ℕ} (hj : j ≤ k) :
    EqOn ((partialV D)^[j] (fun p => f p - taylorVPart k c 0 p))
      (fun p => ((partialV D)^[j] f) p - taylorVPart k c j p) D := by
  induction j with
  | zero => intro p hp; rfl
  | succ j ih =>
    have hjk : j ≤ k := by omega
    have he := ih hjk
    intro p hp
    rw [Function.iterate_succ_apply']
    rw [Calc.partialV_congr he hp]
    have hfj : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1
        (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    rw [DoubleNull.partialV_sub (hD p hp) (hfj.differentiableOn one_ne_zero p hp)
      (taylorVPart_differentiable hDI k c hc j p hp),
      partialV_taylorVPart hDI hD k c hc j hp, Function.iterate_succ_apply']

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1971–1973, L2000–2003): the frozen transverse jets of a classical
function agree with those on a nondegenerate subdomain. -/
theorem iterate_partialV_subset {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) {k : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f D) {j : ℕ} (hj : j ≤ k) :
    EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q := by
  induction j with
  | zero => intro p hp; rfl
  | succ j ih =>
    have he := ih (by omega)
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Calc.partialV_congr he hp]
    have hfj : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1
        (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    exact Model2.partialV_subset hQD hQ hp (hfj.differentiableOn one_ne_zero p (hQD hp))

end CriticalCollapse.Ren227
