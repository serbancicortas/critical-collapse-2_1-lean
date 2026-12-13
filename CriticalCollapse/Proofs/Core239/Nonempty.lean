module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass

/-- Graph node GT-CT-CORE: the second derivative
of a constant has zero Holder seminorm on the source interval. -/
theorem holderSemi_const (β δ c : ℝ) : holderSemi β δ (fun _ => c) = 0 := by
  apply le_antisymm
  · apply Real.sSup_le _ le_rfl
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    simp
  · exact Inv216.norm_two_nonneg_holder

/-- Graph node GT-CT-CORE: a constant trace
has the asserted C²,β regularity and norm bound on its domain. -/
theorem traceBall_const {β δ K a : ℝ} (ha : |a| ≤ K) :
    (fun _ => a) ∈ traceBall β δ K a := by
  have hder : iteratedDerivWithin 2 (fun _ : ℝ => a) (Icc 0 δ) = fun _ => 0 := by
    ext x
    simp [iteratedDerivWithin_const]
  have hH : holderSemi β δ (iteratedDerivWithin 2 (fun _ : ℝ => a) (Icc 0 δ)) = 0 := by
    rw [hder, holderSemi_const]
  have hc : ckNorm 2 δ (fun _ : ℝ => a) ≤ |a| := by
    apply ckNorm_le (abs_nonneg a)
    intro j hj x hx
    by_cases hj0 : j = 0
    · simp [iteratedDerivWithin_const, hj0]
    · simp [iteratedDerivWithin_const, hj0, abs_nonneg]
  refine ⟨⟨contDiffOn_const, ?_⟩, rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    simp [hder]
  · rw [hH, add_zero]
    exact hc.trans ha

/-- Graph node GT-CT-CORE, A0: the
constant ψ(0) is in B_F(ψ), so the ball is nonempty. No interval length
or datum enters the radius beyond the source norm bound. -/
theorem gtCtCore_nonempty {α L Mhat δ : ℝ} {ψ : ℝ → ℝ}
    (hα : 1 / 2 < α) (hL : 0 < L) (hψ : MemY α L ψ)
    (hψM : yNorm α L ψ ≤ Mhat) :
    (traceBall (α - 1 / 2) δ (Inv216.ballRadius α Mhat) (ψ 0)).Nonempty := by
  have hM : 0 ≤ Mhat := yNorm_nonneg.trans hψM
  have hψ0 : |ψ 0| ≤ Mhat := by
    have h := abs_le_ckNorm hψ.1 (j := 0) (by omega) (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)
    simp only [iteratedDerivWithin_zero] at h
    exact h.trans ((le_add_of_nonneg_right ySemi_nonneg).trans hψM)
  have hMK : Mhat ≤ Inv216.ballRadius α Mhat := by
    have hc := Inv216.cA2_ge_four hα
    unfold Inv216.ballRadius
    nlinarith
  exact ⟨fun _ => ψ 0, traceBall_const (hψ0.trans hMK)⟩

end CriticalCollapse.Core239
