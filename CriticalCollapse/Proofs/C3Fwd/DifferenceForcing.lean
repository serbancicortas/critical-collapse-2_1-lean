module

public import CriticalCollapse.Proofs.Fb241.LogJets
public import CriticalCollapse.Proofs.Fb241.QuotientJets

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, DF logarithmic telescope (P52-GAPS L200–203):
the source radius and mixed-radius relative differences yield all normal
log-radius differences and all derivatives of the mixed quotient. The
coefficient is chosen before epsilon, the observation point and the jet
families. This discharges the all-order rational telescope. -/
theorem p53gDpre_log_radius_differences (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ J H : Set ℝ, UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ f g y z : ℝ → ℝ,
      ContDiffOn ℝ k f J → ContDiffOn ℝ k g H →
      ContDiffOn ℝ (k-1:ℕ) y J → ContDiffOn ℝ (k-1:ℕ) z H →
      (∀ v ∈ J, f v ≠ 0) → (∀ v ∈ H, g v ≠ 0) →
      ∀ v q x t ρ : ℝ, v ∈ J → q ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      x/4 ≤ f v → x/4 ≤ g q →
      (∀ j ≤ k, |iteratedDerivWithin j f J v| ≤ C*x*t^j) →
      (∀ j ≤ k, |iteratedDerivWithin j g H q| ≤ C*x*t^j) →
      (∀ j ≤ k, |iteratedDerivWithin j f J v-iteratedDerivWithin j g H q| ≤ C*ρ*x*t^j) →
      (∀ j ≤ k-1, |iteratedDerivWithin j y J v| ≤ C*t^j) →
      (∀ j ≤ k-1, |iteratedDerivWithin j z H q| ≤ C*t^j) →
      (∀ j ≤ k-1, |iteratedDerivWithin j y J v-iteratedDerivWithin j z H q| ≤ C*ρ*t^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |iteratedDerivWithin j (fun a => Real.log (f a)) J v-
          iteratedDerivWithin j (fun a => Real.log (g a)) H q| ≤ K*ρ*t^j) ∧
      (∀ j ≤ k-1,
        |iteratedDerivWithin j (fun a => y a/f a) J v-
          iteratedDerivWithin j (fun a => z a/g a) H q| ≤ (K/x)*ρ*t^j) := by
  obtain ⟨A,hA,hLog⟩ := Fb241.p52gLr_log_weighted k C hC
  obtain ⟨B,hB,hQuot⟩ := Fb241.p52gLr_quotient_weighted (k-1) C hC
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro J H hJ hH f g y z hf hg hy hz hfn hgn v q x t ρ hv hq hx ht hρ
    hrlo hslo hF hG hdF hY hZ hdY
  have hl := hLog J H hJ hH f g hf hg hfn hgn v q x t ρ hv hq hx ht hρ
    hrlo hslo hF hG hdF
  have hfk : ContDiffOn ℝ (k-1:ℕ) f J := hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hgk : ContDiffOn ℝ (k-1:ℕ) g H := hg.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hqbound := hQuot J H hJ hH f g y z hfk hgk hy hz hfn hgn v q x t ρ hv hq hx ht hρ
    hrlo hslo (fun j hj => hF j (hj.trans (Nat.sub_le k 1)))
    (fun j hj => hG j (hj.trans (Nat.sub_le k 1)))
    (fun j hj => hdF j (hj.trans (Nat.sub_le k 1))) hY hZ hdY
  constructor
  · intro j hj hjk
    exact (hl j hj hjk).2.2.trans (by gcongr; linarith)
  · intro j hj
    exact (hqbound j hj).2.2.trans (by gcongr; linarith)

/-- Graph node P53G-DPRE, DF full Leibniz sum (P52-GAPS L203–204):
both scalar/coefficient products have the same exact source power,
so their complete binomial sum has the uniform DF coefficient. -/
theorem p53gDpre_forcing_leibniz (n : ℕ) {x ε V χ w η A B F : ℝ}
    (phi du da db : ℕ → ℝ)
    (hx : 0 < x) (hA : 0 ≤ A)
    (hphi : ∀ j ≤ n, |phi j| ≤ A*x^(((j:ℝ)+1)*w))
    (hdu : ∀ j ≤ n, |du j| ≤ A*x^((j:ℝ)*w-1))
    (hda : ∀ j ≤ n, |da j| ≤ B*ε^χ*V*x^((j:ℝ)*w-1+η))
    (hdb : ∀ j ≤ n, |db j| ≤ B*ε^χ*V*x^(((j:ℝ)+1)*w+η))
    (heq : F = ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
      (phi (n-j)*da j+du (n-j)*db j)) :
    |F| ≤ (2:ℝ)^(n+1)*A*B*ε^χ*V*x^(((n:ℝ)+1)*w+η-1) := by
  let W := ε^χ*V*x^(((n:ℝ)+1)*w+η-1)
  have hproduct {a b p q : ℝ}
      (ha : |a| ≤ A*x^p) (hb : |b| ≤ B*ε^χ*V*x^q)
      (he : p+q=((n:ℝ)+1)*w+η-1) : |a*b| ≤ A*B*W := by
    rw [abs_mul]
    calc
      _ ≤ (A*x^p)*(B*ε^χ*V*x^q) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [W]; rw [← he,Real.rpow_add hx]; ring
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      |phi (n-j)*da j+du (n-j)*db j| ≤ 2*A*B*W := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h1 := hproduct (hphi (n-j) (Nat.sub_le n j)) (hda j hjn)
      (by rw [Nat.cast_sub hjn]; ring)
    have h2 := hproduct (hdu (n-j) (Nat.sub_le n j)) (hdb j hjn)
      (by rw [Nat.cast_sub hjn]; ring)
    exact (abs_add_le _ _).trans (by linarith)
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |(n.choose j:ℝ)*(phi (n-j)*da j+du (n-j)*db j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(2*A*B*W) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hs : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hs,pow_succ]
      dsimp [W]
      ring

end CriticalCollapse.C3Fwd
