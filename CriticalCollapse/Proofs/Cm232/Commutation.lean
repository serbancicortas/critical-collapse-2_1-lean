module

public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- The source commutator in main-2026-12-04.tex L2022 and L2188.
The summation index here is j-1, so its range is exactly 1 through i. -/
noncomputable def waveCommutator (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r f : ℝ × ℝ → ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range i, (i.choose (j+1) : ℝ) *
    (partialU D ((partialV D)^[j+1] (fun q => Real.log (r q))) p *
        ((partialV D)^[i-(j+1)+1] f) p +
      ((partialV D)^[j+2] (fun q => Real.log (r q))) p * mixedV I D (i-(j+1)) f p)

/-- Graph nodes P:renormalized-phi-lemma#commuted-equation-identity and
P:main-proposition-exterior-region#difference-system (L2019–2022, L2185–2188):
the source rectangle is the closure of its interior for mixed-partial calculus. -/
theorem product_subset_closure_interior {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) :
    I ×ˢ J ⊆ closure (interior (I ×ˢ J)) := by
  have hc : Convex ℝ (I ×ˢ J) := hI.convex.prod hJ.convex
  have hn : (interior (I ×ˢ J)).Nonempty := by
    rw [interior_prod_eq]
    exact (Calc.interior_nonempty_of_ordConnected hI hIn).prod
      (Calc.interior_nonempty_of_ordConnected hJ hJn)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure

/-- Graph nodes P:renormalized-phi-lemma#commuted-equation-identity and
P:main-proposition-exterior-region#difference-system (L2019–2022, L2185–2188):
Leibniz commutation of the inhomogeneous wave equation. The mixed source H
is differentiated using the PDE, so only C(i+1) of the scalar is needed. -/
theorem commute_wave {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) {i : ℕ} {r f H F : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (i+2 : ℕ) r (I ×ˢ J))
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p)
    (hf : ContDiffOn ℝ (i+1 : ℕ) f (I ×ˢ J))
    (hH : ContDiffOn ℝ i H (I ×ˢ J))
    (hbase : ∀ p ∈ I ×ˢ J, HasDerivWithinAt
      (fun u => partialV (I ×ˢ J) f (u,p.2)) (H p) I p.1)
    (heq : EqOn (fun p => 2 * H p +
      partialU (I ×ˢ J) (fun q => Real.log (r q)) p * partialV (I ×ˢ J) f p +
      partialV (I ×ˢ J) (fun q => Real.log (r q)) p * partialU (I ×ˢ J) f p) F (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    2 * mixedV I (I ×ˢ J) (i+1) f p +
      partialU (I ×ˢ J) (fun q => Real.log (r q)) p * ((partialV (I ×ˢ J))^[i+1] f) p +
      partialV (I ×ˢ J) (fun q => Real.log (r q)) p * mixedV I (I ×ˢ J) i f p =
      ((partialV (I ×ˢ J))^[i] F) p - waveCommutator I (I ×ˢ J) r f i p := by
  let D := I ×ˢ J
  let w := fun q => Real.log (r q)
  have hw : ContDiffOn ℝ (i+2 : ℕ) w D := hr.log (fun q hq => (hrpos q hq).ne')
  have hA : ContDiffOn ℝ i (partialU D w) D :=
    (Calc.contDiffOn_partialU hD hw).of_le (by norm_cast; omega)
  have hB : ContDiffOn ℝ i (partialV D w) D :=
    (Calc.contDiffOn_partialV hD hw).of_le (by norm_cast; omega)
  have hP := Calc.contDiffOn_partialU hD hf
  have hQ := Calc.contDiffOn_partialV hD hf
  have he := Calc.iterate_partialV_congr i heq hp
  rw [Bnc04b.auxiliaryNormal_add hD i
      ((contDiffOn_const.mul hH).add (hA.mul hQ)) (hB.mul hP) p hp,
    Bnc04b.auxiliaryNormal_add hD i (contDiffOn_const.mul hH) (hA.mul hQ) p hp,
    Bnc04b.auxiliaryNormal_const_mul hD i 2 hH p hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hD hA hQ hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hD hB hP hp] at he
  have hm := (GGGou2.pureV_mixed_derivative hI hJ hJn hD i hf hH hbase p hp).derivWithin
    (Calc.uniqueDiffOn_of_ordConnected hI hIn p.1 hp.1)
  change mixedV I D (i+1) f p = _ at hm
  have hcl := product_subset_closure_interior hI hJ hIn hJn
  have hsum : Bnc04b.auxiliaryJetProduct i
      (fun j => ((partialV D)^[j] (partialU D w)) p)
      (fun j => ((partialV D)^[j] (partialV D f)) p) +
      Bnc04b.auxiliaryJetProduct i
      (fun j => ((partialV D)^[j] (partialV D w)) p)
      (fun j => ((partialV D)^[j] (partialU D f)) p) =
      partialU D w p * ((partialV D)^[i+1] f) p +
      partialV D w p * mixedV I D i f p + waveCommutator I D r f i p := by
    unfold Bnc04b.auxiliaryJetProduct
    rw [← Finset.sum_add_distrib]
    have ht : ∀ j ∈ Finset.range (i+1),
        (i.choose j : ℝ) * ((partialV D)^[j] (partialU D w)) p *
          ((partialV D)^[i-j] (partialV D f)) p +
        (i.choose j : ℝ) * ((partialV D)^[j] (partialV D w)) p *
          ((partialV D)^[i-j] (partialU D f)) p =
        (i.choose j : ℝ) * (partialU D ((partialV D)^[j] w) p *
          ((partialV D)^[i-j+1] f) p + ((partialV D)^[j+1] w) p *
          mixedV I D (i-j) f p) := by
      intro j hj
      have hjle : j ≤ i := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [Calc.iterate_partialV_partialU_comm hD hcl j
          (hw.of_le (by norm_cast; omega)) hp,
        Calc.iterate_partialV_partialU_comm hD hcl (i-j)
          (hf.of_le (by norm_cast; omega)) hp,
        mixedV_eq_partialU (Calc.uniqueDiffOn_of_ordConnected hI hIn) hD
          (hf.of_le (by norm_cast; omega)) hp]
      simp only [Function.iterate_succ_apply]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero,
      id_eq, Nat.sub_zero, Nat.zero_add, Function.iterate_one]
    unfold waveCommutator
    dsimp only [w]
    ring
  change 2 * _ + _ + _ = _ at he
  rw [← hm] at he
  linarith [hsum]

end CriticalCollapse.Cm232
