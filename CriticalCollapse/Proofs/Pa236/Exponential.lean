module

public import CriticalCollapse.Proofs.Pa236.Product

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L63–64): the exponential chain rule
and Leibniz induction give uniform weighted bounds for every lapse jet.
The coefficient is fixed before the interval, function, and scales. -/
theorem p52gPa_exponential_jets (n : ℕ) (C₀ L : ℝ) (hC₀ : 0 < C₀) (_hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (J : Set ℝ), UniqueDiffOn ℝ J → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ n f J → ∀ S t : ℝ, 0 ≤ S → 0 ≤ t →
      (∀ v ∈ J, Real.exp (f v) ≤ C₀*S) →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ v ∈ J,
        |iteratedDerivWithin j f J v| ≤ L*t^j) →
      ∀ j ≤ n, ∀ v ∈ J,
        |iteratedDerivWithin j (fun z => Real.exp (f z)) J v| ≤ C*S*t^j := by
  induction n with
  | zero =>
    refine ⟨C₀,hC₀,?_⟩
    intro J hJ f hf S t hS ht hb hd j hj v hv
    have hj0 : j = 0 := by omega
    simpa [hj0, abs_of_pos (Real.exp_pos _)] using hb v hv
  | succ n ih =>
    obtain ⟨C,hC,hbound⟩ := ih
    let K : ℝ := (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * C * L
    refine ⟨max C K, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro J hJ f hf S t hS ht hb hd j hj v hv
    have hfN : ContDiffOn ℝ n f J := hf.of_le (by exact_mod_cast (Nat.le_succ n))
    have hprev := hbound J hJ f hfN S t hS ht hb
      (fun j hj hjn => hd j hj (hjn.trans (Nat.le_succ n)))
    by_cases hjn : j ≤ n
    · exact (hprev j hjn v hv).trans (by gcongr; exact le_max_left _ _)
    · have hje : j = n+1 := by omega
      subst j
      have hder : EqOn (derivWithin (fun z => Real.exp (f z)) J)
          ((fun z => Real.exp (f z)) * derivWithin f J) J := by
        intro z hz
        have hdF := (hf.differentiableOn (by exact_mod_cast (show n+1 ≠ 0 by omega)) z hz).hasDerivWithinAt
        simpa only [Pi.mul_apply] using (hdF.exp.derivWithin (hJ z hz))
      have hdf : ContDiffOn ℝ n (derivWithin f J) J :=
        hf.derivWithin hJ (by norm_cast)
      have hfb : ∀ a ≤ n, |iteratedDerivWithin a (fun z => Real.exp (f z)) J v| ≤
          C*S*t^a := fun a ha => hprev a ha v hv
      have hgb : ∀ a ≤ n, |iteratedDerivWithin a (derivWithin f J) J v| ≤
          L*t*t^a := by
        intro a ha
        rw [← iteratedDerivWithin_succ']
        simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
          hd (a+1) (by omega) (by omega) v hv
      have hp := p52gPa_product_bound hJ hv hfN.exp hdf ht hfb hgb
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder hv]
      calc
        |iteratedDerivWithin n ((fun z => Real.exp (f z)) * derivWithin f J) J v| ≤
            K*S*t^(n+1) := by
          convert hp using 1
          simp only [K, pow_succ]
          ring
        _ ≤ max C K * S * t^(n+1) := by gcongr; exact le_max_right _ _

end CriticalCollapse.Pa236
