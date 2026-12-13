module

public import CriticalCollapse.Proofs.GGGou2.Directional
public import CriticalCollapse.Proofs.GGGou2.LowOrders
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- Graph node GG-GOU (GTCONT-GAPS L.70, Step A): iterated frozen `u`
derivatives only depend on values on their within-domain set. -/
theorem iterate_partialU_congr {S : Set (ℝ × ℝ)} (j : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g S →
      EqOn ((partialU S)^[j] f) ((partialU S)^[j] g) S := by
  induction j with
  | zero => intro f g h; exact h
  | succ j ih =>
    intro f g h p hp
    simp only [Function.iterate_succ_apply]
    exact ih (fun q hq => Calc.partialU_congr h hq) hp

/-- Graph node GG-GOU (GTCONT-GAPS L.70, Step A): taking `j` pure frozen
`u` derivatives uses exactly `j` orders of regularity. -/
theorem contDiffOn_iterate_partialU {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) (j : ℕ) :
    ∀ (n : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + j : ℕ) f S →
      ContDiffOn ℝ n ((partialU S)^[j] f) S := by
  induction j with
  | zero => intro n f hf; simpa using hf
  | succ j ih =>
    intro n f hf
    rw [Function.iterate_succ_apply]
    exact ih n (Calc.contDiffOn_partialU hS (n := n + j) (by simpa [Nat.add_assoc] using hf))

/-- Graph node GG-GOU (GTCONT-GAPS L.87, Step A): pure frozen derivatives
restricted to a characteristic edge are the iterated within-edge derivatives. -/
theorem iterate_partialU_edge {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hQ : UniqueDiffOn ℝ (I ×ˢ J)) {v : ℝ} (hv : v ∈ J) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (I ×ˢ J)) :
    ∀ u ∈ I, ((partialU (I ×ˢ J))^[n] f) (u, v) =
      iteratedDerivWithin n (fun s => f (s, v)) I u := by
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    have hg : ContDiffOn ℝ 1 ((partialU (I ×ˢ J))^[n] f) (I ×ˢ J) :=
      contDiffOn_iterate_partialU hQ n 1 (by simpa [Nat.add_comm] using hf)
    have hd := Calc.hasDerivWithinAt_slice_partialU hv (hg.differentiableOn one_ne_zero (u, v) ⟨hu, hv⟩)
    have heq : EqOn (fun s => ((partialU (I ×ˢ J))^[n] f) (s, v))
        (iteratedDerivWithin n (fun s => f (s, v)) I) I :=
      ih (hf.of_le (by norm_cast; omega))
    rw [← derivWithin_congr heq (heq hu)]
    exact (hd.derivWithin (hI u hu)).symm

/-- Graph node GG-GOU (GTCONT-GAPS Step A, L.111-113): all higher pure
`u` derivatives have their transverse derivative, including the top order.
Repeated asymmetric Schwarz uses only the stated forcing regularity. -/
theorem pureU_mixed_derivative {I J : Set ℝ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hInt : I.Nontrivial) (hQ : UniqueDiffOn ℝ (I ×ˢ J))
    (n : ℕ) {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J))
    (hH : ContDiffOn ℝ n H (I ×ˢ J))
    (hbase : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => partialU (I ×ˢ J) f (p.1, t))
      (H p) J p.2) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt
      (fun t => ((partialU (I ×ˢ J))^[n + 1] f) (p.1, t))
      (((partialU (I ×ˢ J))^[n] H) p) J p.2 := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hprev := ih (hf.of_le (by norm_cast; omega)) (hH.of_le (by norm_cast; omega))
    have hg : ContDiffOn ℝ 1 ((partialU (I ×ˢ J))^[n + 1] f) (I ×ˢ J) :=
      contDiffOn_iterate_partialU hQ (n + 1) 1 (by simpa [Nat.add_assoc, Nat.add_comm] using hf)
    have hgu : ContDiffOn ℝ 0 ((partialU (I ×ˢ J))^[n + 2] f) (I ×ˢ J) :=
      contDiffOn_iterate_partialU hQ (n + 2) 0 (by simpa [Nat.add_assoc] using hf)
    have hgv : ContDiffOn ℝ 1 ((partialU (I ×ˢ J))^[n] H) (I ×ˢ J) :=
      contDiffOn_iterate_partialU hQ n 1 (by simpa [Nat.add_comm] using hH)
    have hguv : ContDiffOn ℝ 0 ((partialU (I ×ˢ J))^[n + 1] H) (I ×ˢ J) :=
      contDiffOn_iterate_partialU hQ (n + 1) 0 (by simpa using hH)
    have hdug : ∀ p ∈ I ×ˢ J, HasDerivWithinAt
        (fun s => ((partialU (I ×ˢ J))^[n + 1] f) (s, p.2))
        (((partialU (I ×ˢ J))^[n + 2] f) p) I p.1 := by
      intro p hp
      simpa only [Function.iterate_succ_apply'] using
        Calc.hasDerivWithinAt_slice_partialU hp.2 (hg.differentiableOn one_ne_zero p hp)
    have hdugv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt
        (fun s => ((partialU (I ×ˢ J))^[n] H) (s, p.2))
        (((partialU (I ×ˢ J))^[n + 1] H) p) I p.1 := by
      intro p hp
      simpa only [Function.iterate_succ_apply'] using
        Calc.hasDerivWithinAt_slice_partialU hp.2 (hgv.differentiableOn one_ne_zero p hp)
    exact schwarz_finite_reverse hI hJ hInt hg.continuousOn hgu.continuousOn
      hgv.continuousOn hguv.continuousOn hdug hprev hdugv

/-- Graph node GG-GOU, conclusion (c), `u` identity (GTCONT-GAPS L.91-93,
Step A): the exported pure-derivative Volterra identity on the whole rectangle.
Every derivative is the frozen within-domain derivative; the edge term is the
iterated within-edge derivative. -/
theorem volterraU_identity {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (n : ℕ) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ n H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hbase : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f (p.1, t))
        (H p) (uIcc v₀ v₁) p.2) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
        iteratedDerivWithin (n + 1) (fun u => f (u, v₀)) (uIcc u₀ u₁) p.1 +
          ∫ t in v₀..p.2, ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (p.1, t) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hd := pureU_mixed_derivative ordConnected_uIcc ordConnected_uIcc
    ⟨u₀, left_mem_uIcc, u₁, right_mem_uIcc, hu⟩ hQ n hf hH hbase
  have hHc : ContinuousOn ((partialU Q)^[n] H) Q :=
    (contDiffOn_iterate_partialU hQ n 0 (by simpa only [Nat.zero_add] using hH)).continuousOn
  intro p hp
  have hsub : uIcc v₀ p.2 ⊆ J := uIcc_subset_uIcc left_mem_uIcc hp.2
  have hid := ftc_uIcc (f := fun t => ((partialU Q)^[n + 1] f) (p.1, t))
    (f' := fun t => ((partialU Q)^[n] H) (p.1, t))
    (fun t ht => (hd (p.1, t) ⟨hp.1, hsub ht⟩).mono hsub)
    (hHc.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => ⟨hp.1, hsub ht⟩))
  rw [iterate_partialU_edge (uniqueDiffOn_uIcc_of_ne hu) hQ left_mem_uIcc (n + 1) hf p.1 hp.1] at hid
  exact hid

/-- Graph node GG-GOU (GTCONT-GAPS L.87, Step A): pure frozen `v`
derivatives restricted to a characteristic edge are its iterated derivatives. -/
theorem iterate_partialV_edge {I J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hQ : UniqueDiffOn ℝ (I ×ˢ J)) {u : ℝ} (hu : u ∈ I) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (I ×ˢ J)) :
    ∀ v ∈ J, ((partialV (I ×ˢ J))^[n] f) (u, v) =
      iteratedDerivWithin n (fun s => f (u, s)) J v := by
  induction n with
  | zero => intro v _; simp
  | succ n ih =>
    intro v hv
    rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    have hg : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[n] f) (I ×ˢ J) :=
      Calc.contDiffOn_iterate_partialV hQ n 1 (by simpa [Nat.add_comm] using hf)
    have hd := Calc.hasDerivWithinAt_slice_partialV hu (hg.differentiableOn one_ne_zero (u, v) ⟨hu, hv⟩)
    have heq : EqOn (fun s => ((partialV (I ×ˢ J))^[n] f) (u, s))
        (iteratedDerivWithin n (fun s => f (u, s)) J) J :=
      ih (hf.of_le (by norm_cast; omega))
    rw [← derivWithin_congr heq (heq hv)]
    exact (hd.derivWithin (hJ v hv)).symm

/-- Graph node GG-GOU (GTCONT-GAPS Step A, L.111-113): the transverse
`u` derivative of every pure frozen `v` derivative, including the top order. -/
theorem pureV_mixed_derivative {I J : Set ℝ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hJnt : J.Nontrivial) (hQ : UniqueDiffOn ℝ (I ×ˢ J))
    (n : ℕ) {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J))
    (hH : ContDiffOn ℝ n H (I ×ˢ J))
    (hbase : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => partialV (I ×ˢ J) f (s, p.2))
      (H p) I p.1) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt
      (fun s => ((partialV (I ×ˢ J))^[n + 1] f) (s, p.2))
      (((partialV (I ×ˢ J))^[n] H) p) I p.1 := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hprev := ih (hf.of_le (by norm_cast; omega)) (hH.of_le (by norm_cast; omega))
    have hg : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[n + 1] f) (I ×ˢ J) :=
      Calc.contDiffOn_iterate_partialV hQ (n + 1) 1 (by simpa [Nat.add_assoc, Nat.add_comm] using hf)
    have hgv : ContDiffOn ℝ 0 ((partialV (I ×ˢ J))^[n + 2] f) (I ×ˢ J) :=
      Calc.contDiffOn_iterate_partialV hQ (n + 2) 0 (by simpa [Nat.add_assoc] using hf)
    have hgu : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[n] H) (I ×ˢ J) :=
      Calc.contDiffOn_iterate_partialV hQ n 1 (by simpa [Nat.add_comm] using hH)
    have hgvu : ContDiffOn ℝ 0 ((partialV (I ×ˢ J))^[n + 1] H) (I ×ˢ J) :=
      Calc.contDiffOn_iterate_partialV hQ (n + 1) 0 (by simpa using hH)
    have hdvg : ∀ p ∈ I ×ˢ J, HasDerivWithinAt
        (fun t => ((partialV (I ×ˢ J))^[n + 1] f) (p.1, t))
        (((partialV (I ×ˢ J))^[n + 2] f) p) J p.2 := by
      intro p hp
      simpa only [Function.iterate_succ_apply'] using
        Calc.hasDerivWithinAt_slice_partialV hp.1 (hg.differentiableOn one_ne_zero p hp)
    have hdvgu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt
        (fun t => ((partialV (I ×ˢ J))^[n] H) (p.1, t))
        (((partialV (I ×ˢ J))^[n + 1] H) p) J p.2 := by
      intro p hp
      simpa only [Function.iterate_succ_apply'] using
        Calc.hasDerivWithinAt_slice_partialV hp.1 (hgu.differentiableOn one_ne_zero p hp)
    exact schwarz_finite hI hJ hJnt hg.continuousOn hgu.continuousOn
      hgv.continuousOn hgvu.continuousOn hprev hdvg hdvgu

/-- Graph node GG-GOU, conclusion (c), `v` identity (GTCONT-GAPS L.91-93,
Step A): the exported symmetric pure-derivative Volterra identity. -/
theorem volterraV_identity {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (n : ℕ) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ n H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hbase : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f (s, p.2))
        (H p) (uIcc u₀ u₁) p.1) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
        iteratedDerivWithin (n + 1) (fun v => f (u₀, v)) (uIcc v₀ v₁) p.2 +
          ∫ s in u₀..p.1, ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (s, p.2) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hd := pureV_mixed_derivative ordConnected_uIcc ordConnected_uIcc
    ⟨v₀, left_mem_uIcc, v₁, right_mem_uIcc, hv⟩ hQ n hf hH hbase
  have hHc : ContinuousOn ((partialV Q)^[n] H) Q :=
    (Calc.contDiffOn_iterate_partialV hQ n 0 (by simpa only [Nat.zero_add] using hH)).continuousOn
  intro p hp
  have hsub : uIcc u₀ p.1 ⊆ I := uIcc_subset_uIcc left_mem_uIcc hp.1
  have hid := ftc_uIcc (f := fun s => ((partialV Q)^[n + 1] f) (s, p.2))
    (f' := fun s => ((partialV Q)^[n] H) (s, p.2))
    (fun s hs => (hd (s, p.2) ⟨hsub hs, hp.2⟩).mono hsub)
    (hHc.comp (Continuous.continuousOn (by fun_prop)) (fun s hs => ⟨hsub hs, hp.2⟩))
  rw [iterate_partialV_edge (uniqueDiffOn_uIcc_of_ne hv) hQ left_mem_uIcc (n + 1) hf p.2 hp.2] at hid
  exact hid

end CriticalCollapse.GGGou2
