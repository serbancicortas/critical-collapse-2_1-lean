module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set

/-- Exact matching-curve power relation for the cancelled lapse integral
at arXiv v1 L.1861--1813. The coefficient is fixed before either canonical
sign and before the outgoing point. -/
theorem matchingWidth_exact (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ k > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ V : ℝ, V < 0 →
      |V|=k*|uCurve c Λ (-|V|^(2*n))|^((6*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hcp : cp^2=(2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  obtain ⟨k,hk,Hk⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) cp hcp Λ hΛ
  refine ⟨k,hk,?_⟩
  intro c hc V hV
  have hc0 : c^2 ≠ 0 := by
    rw [hc]
    exact (div_pos (by linarith only [hnR]) (by positivity)).ne'
  have hvc : vCurve c Λ=vCurve cp Λ := by
    unfold vCurve zC alphaC
    rw [hc,hcp]
  have H := SmallB151.VC_uC n (by omega : 1 ≤ n) hc0 hΛ.ne hV.le
  rw [hvc,Hk] at H
  have hbeta : 2-alphaC cp=(6*(n:ℝ)-1)/(4*(n:ℝ)^2) := by
    simpa only [alphaC] using Energy2.two_sub_alpha_eq n (by omega : 1 ≤ n) cp hcp
  rw [hbeta] at H
  rw [abs_of_neg hV] at H ⊢
  linarith only [H]

end CriticalCollapse.B0ChainARecovery.Prio4
