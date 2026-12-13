module

public import CriticalCollapse.Proofs.Bnc293.OutgoingJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2 Loc4 Loc4b

/-- Graph node BN-06: the outgoing
direction in physical coordinates is (d_rho+d_t)/2, within the given domain. -/
theorem bn06_half_direction {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) :
    dirD D (1/2,1/2) f p = (1/2 : ℝ) * (partialU D f p + partialV D f p) := by
  have he : ((1/2,1/2) : ℝ × ℝ) =
      (1/2 : ℝ) • ((1,0) : ℝ × ℝ) + (1/2 : ℝ) • ((0,1) : ℝ × ℝ) := by
    ext <;> norm_num
  simp only [dirD, he, map_add, map_smul, smul_eq_mul, partialU, partialV]
  ring

/-- Graph node BN-06: differentiating
a canonical mixed derivative in the outgoing direction gives the two adjacent
mixed derivatives. Schwarz is used only at the available within-domain order. -/
theorem bn06_mixed_half_direction {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i+j+1 : ℕ) f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dirD D (1/2,1/2) ((partialV D)^[j] ((partialU D)^[i] f)) p =
      (1/2 : ℝ) * ((partialV D)^[j+1] ((partialU D)^[i] f) p +
        (partialV D)^[j] ((partialU D)^[i+1] f) p) := by
  have hg : ContDiffOn ℝ (j+1 : ℕ) ((partialU D)^[i] f) D :=
    contDiffOn_iterate_dirD (e := (1,0)) hD i (j+1)
      (by convert hf using 1; congr 1; omega)
  rw [bn06_half_direction,
    ← iterV_partialU_comm hD hcl j hg hp,
    Function.iterate_succ_apply', Function.iterate_succ_apply']
  ring

/-- Graph node BN-06: the binomial
expansion of an arbitrary finite outgoing derivative on a domain with dense
interior; regularity is ContDiffOn at exactly the differentiation order. -/
theorem bn06_directional_binomial {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    EqOn ((dirD D (1/2,1/2))^[n] f)
      (fun p => (1/2 : ℝ)^n * ∑ ij ∈ antidiagonal n,
        (n.choose ij.1 : ℝ) * (partialV D)^[ij.2] ((partialU D)^[ij.1] f) p) D := by
  induction n with
  | zero => intro p hp; simp
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have reg : ∀ ij ∈ antidiagonal n,
        ContDiffOn ℝ 1 ((partialV D)^[ij.2] ((partialU D)^[ij.1] f)) D := by
      intro ij hij
      have he : ij.1+ij.2=n := by simpa using hij
      apply contDiffOn_iterate_dirD (e := (0,1)) hD ij.2 1
      apply contDiffOn_iterate_dirD (e := (1,0)) hD ij.1 (1+ij.2)
      convert hf using 1
      congr 1
      omega
    intro p hp
    rw [Function.iterate_succ_apply']
    have hi := iterate_dirD_congr (e := (1/2,1/2)) 1 (ih hn) hp
    simp only [Function.iterate_one] at hi
    rw [hi]
    have hs := iterate_dirD_sum (e := (1/2,1/2)) hD (antidiagonal n)
      (fun ij => (1/2 : ℝ)^n * (n.choose ij.1 : ℝ)) 1 reg hp
    simp only [Function.iterate_one] at hs
    have he : (fun q => (1/2 : ℝ)^n * ∑ ij ∈ antidiagonal n,
        (n.choose ij.1 : ℝ) * (partialV D)^[ij.2] ((partialU D)^[ij.1] f) q) =
        (fun q => ∑ ij ∈ antidiagonal n,
          ((1/2 : ℝ)^n * (n.choose ij.1 : ℝ)) *
            (partialV D)^[ij.2] ((partialU D)^[ij.1] f) q) := by
      funext q
      simp only [Finset.mul_sum, mul_assoc]
    rw [he, hs]
    have ht : ∀ ij ∈ antidiagonal n,
        dirD D (1/2,1/2) ((partialV D)^[ij.2] ((partialU D)^[ij.1] f)) p =
          (1/2 : ℝ) * ((partialV D)^[ij.2+1] ((partialU D)^[ij.1] f) p +
            (partialV D)^[ij.2] ((partialU D)^[ij.1+1] f) p) := by
      intro ij hij
      apply bn06_mixed_half_direction hD hcl ij.1 ij.2 _ hp
      have he : ij.1+ij.2=n := by simpa using hij
      simpa only [he] using hf
    rw [Finset.sum_congr rfl (fun ij hij => congrArg
      (fun z : ℝ => ((1/2 : ℝ)^n * (n.choose ij.1 : ℝ)) * z) (ht ij hij))]
    dsimp only
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => (partialV D)^[j] ((partialU D)^[i] f) p) n]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    have he : ij.1+ij.2=n := by simpa using hij
    have hc : n.choose ij.2 = n.choose ij.1 := Nat.choose_symm_of_eq_add (by omega)
    rw [hc]
    rw [pow_succ]
    ring

/-- Graph node BN-06: temporal
derivatives of a centre trace are the iterated frozen temporal partials. -/
theorem bn06_trace_iterated {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ t ∈ I, iteratedDerivWithin n (fun s => f (0,s)) I t =
      (partialV D)^[n] f (0,t) := by
  induction n with
  | zero => intro t ht; rfl
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hv : ContDiffOn ℝ 1 ((partialV D)^[n] f) D :=
      contDiffOn_iterate_dirD (e := (0,1)) hD n 1 (by simpa [Nat.add_comm] using hf)
    intro t ht
    rw [iteratedDerivWithin_succ,
      derivWithin_congr (ih hn) (ih hn t ht), Function.iterate_succ_apply']
    exact locexJet_trace_derivWithin hI hm (hv.differentiableOn one_ne_zero) ht

/-- Graph node BN-06: the source's
outgoing centre-jet formula equals actual iterated within-domain directional
derivatives; it is not an extra jet-matching assumption. -/
theorem bn06_outgoingCentreJet_eq_directional {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hI : UniqueDiffOn ℝ I) (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    {t : ℝ} (ht : t ∈ I) :
    outgoingCentreJet I (centreJet D f) n t =
      (dirD D (1/2,1/2))^[n] f (0,t) := by
  rw [bn06_directional_binomial hD hcl n hf (hm t ht)]
  dsimp only
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold outgoingCentreJet
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  have hf' : ContDiffOn ℝ (n-k) ((partialU D)^[k] f) D :=
    contDiffOn_iterate_dirD (e := (1,0)) hD k (n-k)
      (by simpa only [Nat.sub_add_cancel hk'] using hf)
  rw [show centreJet D f k = (fun s => (partialU D)^[k] f (0,s)) from rfl,
    bn06_trace_iterated hD hI hm (n-k) hf' t ht]

end CriticalCollapse.Bnc293
