module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Exact matching-coordinate power at arXiv v1 L.1864. The coefficient is
fixed before either canonical sign and before the outgoing point. -/
theorem matching_curve_exact (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ k > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ V < 0,
      let m := |uCurve c Λ (-|V|^(2*n))|
      0 < m ∧ |V|=k*m^((6*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
  let q : ℝ := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  have hcp : (Real.sqrt q)^2=(2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq.le
  obtain ⟨k,hk,Hk⟩ := SmallB151.VC_eq_neg n (by omega) (Real.sqrt q) hcp Λ hΛ
  refine ⟨k,hk,?_⟩
  intro c hc V hV m
  have he : c^2=(Real.sqrt q)^2 := hc.trans hcp.symm
  have hcurve : vCurve c Λ=vCurve (Real.sqrt q) Λ := by
    unfold vCurve zC alphaC; rw [he]
  have hVC (u : ℝ) : coordV n (vCurve c Λ u) = -(k*|u|^(2-alphaC c)) := by
    simpa only [hcurve,alphaC,he] using Hk u
  let a := uCurve c Λ (-|V|^(2*n))
  have ha : a < 0 := SmallB151.uCurve_neg hΛ.ne
    (neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)).ne
  have hm : 0 < m := abs_pos.mpr ha.ne
  have hca : coordV n (vCurve c Λ a) = V :=
    SmallB151.VC_uC n (by omega) (hc.trans_ne hq.ne') hΛ.ne hV.le
  refine ⟨hm,?_⟩
  rw [← hca,hVC,abs_neg,abs_of_pos (mul_pos hk (Real.rpow_pos_of_pos hm _))]
  change k*m^(2-c^2*(c^2+1))=_
  rw [Energy2.two_sub_alpha_eq n (by omega) c hc]

end CriticalCollapse.B0ChainARecovery.Prio3
