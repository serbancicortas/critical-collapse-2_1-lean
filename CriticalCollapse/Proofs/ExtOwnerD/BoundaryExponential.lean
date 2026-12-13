module

public import CriticalCollapse.Proofs.Pa236.Exponential

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-MIX: lapse jets
at a boundary point are bounded using only the log-lapse jets at that
point. No estimate away from the characteristic is assumed. -/
theorem boundary_exponential_jets (n : ℕ) (C₀ L : ℝ)
    (hC₀ : 0 < C₀) (_hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Set ℝ), UniqueDiffOn ℝ J →
    ∀ f : ℝ → ℝ, ContDiffOn ℝ n f J →
    ∀ v S t : ℝ, v ∈ J → 0 ≤ S → 0 ≤ t →
    Real.exp (f v) ≤ C₀*S →
    (∀ j : ℕ, 1 ≤ j → j ≤ n → |iteratedDerivWithin j f J v| ≤ L*t^j) →
    ∀ j ≤ n, |iteratedDerivWithin j (fun z => Real.exp (f z)) J v| ≤ C*S*t^j := by
  induction n with
  | zero =>
    refine ⟨C₀,hC₀,?_⟩
    intro J hJ f hf v S t hv hS ht hb hd j hj
    have hj0 : j = 0 := by omega
    simpa [hj0,abs_of_pos (Real.exp_pos _)] using hb
  | succ n ih =>
    obtain ⟨C,hC,hbound⟩ := ih
    let K := (2:ℝ)^n*C*L
    refine ⟨max C K,hC.trans_le (le_max_left _ _),?_⟩
    intro J hJ f hf v S t hv hS ht hb hd j hj
    have hfN : ContDiffOn ℝ n f J := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hprev := hbound J hJ f hfN v S t hv hS ht hb
      (fun j hj hjn => hd j hj (hjn.trans (Nat.le_succ n)))
    by_cases hjn : j ≤ n
    · exact (hprev j hjn).trans (by gcongr; exact le_max_left _ _)
    · have hje : j = n+1 := by omega
      subst j
      have he : EqOn (derivWithin (fun z => Real.exp (f z)) J)
          ((fun z => Real.exp (f z))*derivWithin f J) J := by
        intro z hz
        have hh := (hf.differentiableOn (by simp) z hz).hasDerivWithinAt
        simpa only [Pi.mul_apply] using hh.exp.derivWithin (hJ z hz)
      have hdf : ContDiffOn ℝ n (derivWithin f J) J := hf.derivWithin hJ (by norm_cast)
      have hfb : ∀ a ≤ n, |iteratedDerivWithin a (fun z => Real.exp (f z)) J v| ≤
          C*S*t^a := fun a ha => hprev a ha
      have hgb : ∀ a ≤ n, |iteratedDerivWithin a (derivWithin f J) J v| ≤ L*t*t^a := by
        intro a ha
        rw [← iteratedDerivWithin_succ']
        simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd (a+1) (by omega) (by omega)
      have hp := Pa236.p52gPa_product_bound hJ hv hfN.exp hdf ht hfb hgb
      have hsum : (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hsum] at hp
      rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr he hv]
      calc
        _ ≤ K*S*t^(n+1) := by
          convert hp using 1
          simp only [K,pow_succ]
          ring
        _ ≤ max C K*S*t^(n+1) := by gcongr; exact le_max_right _ _

end CriticalCollapse.ExtOwnerD
