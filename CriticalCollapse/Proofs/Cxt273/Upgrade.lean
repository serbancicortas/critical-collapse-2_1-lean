module

public import CriticalCollapse.Proofs.Cxt273.UpgradeStep
public import CriticalCollapse.Proofs.CextO3.C3FiniteRestart
public import CriticalCollapse.Proofs.Cxt273.X3Class

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b YClass CextO3 ZClass Rho260
open scoped ENNReal

/-- Graph node C3-UPG, consumed clauses (i) and the tracked finiteness
part of (ii): the actual old/far/restart
construction closes a finite induction, on the entire closed triangle.
This theorem does not assert the separate quantitative clause (iv). -/
theorem c3Upg_classical_tracked {Λ α R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haR : a ≤ 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D) (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ContDiffOn ℝ 3 Ω (centreTriangle 0 a) ∧
    ContDiffOn ℝ 4 r (centreTriangle 0 a) ∧
    ContDiffOn ℝ 3 φ (centreTriangle 0 a) ∧
    c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤ ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
  obtain ⟨CP,hCP,hstep⟩ := c3Upg_step hΛ hα ha haR hdev hd hD hv
  let M2 := max (yNorm α R d) CP
  let l0 := rhoC3V0 Λ α M2
  have hM : 0 ≤ M2 := hCP.trans (le_max_right _ _)
  obtain ⟨hl0,hbase⟩ := c3Upg_base Λ α R M2 hΛ hα hdev.1 hM
  have hb := hbase d hd (le_max_left _ _) D Ω r φ hdev a ha haR hD
  rw [show rhoC3V0 Λ α M2 = l0 from rfl] at hb
  by_cases hal0 : a ≤ l0
  · simpa only [min_eq_left hal0] using hb
  have hl0a : l0 ≤ a := (lt_of_not_ge hal0).le
  have hbase0 : min a l0=l0 := min_eq_right hl0a
  rw [hbase0] at hb
  have hiter : ∀ k : ℕ,
      ContDiffOn ℝ 3 Ω (centreTriangle 0 (c3RestartTime a l0 k)) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 (c3RestartTime a l0 k)) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 (c3RestartTime a l0 k)) ∧
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 (c3RestartTime a l0 k))) (pullbackRhoT φ) < ⊤ ∧
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 (c3RestartTime a l0 k))) (pullbackRhoT r) < ⊤ ∧
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 (c3RestartTime a l0 k)))
        (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
    intro k
    induction k with
    | zero => simpa only [c3RestartTime,Nat.cast_zero,zero_mul,add_zero,hbase0] using hb
    | succ k ih =>
      let τ := c3RestartTime a l0 k
      have hτbounds := c3RestartTime_bounds hl0 hl0a k
      have hnext : c3RestartTime a l0 (k+1)=min a (τ+3*l0/4) := c3RestartTime_step hl0 k
      rw [hnext]
      by_cases hτa : τ < a
      · exact hstep τ (by linarith [hτbounds.1]) hτa ih.1 ih.2.1 ih.2.2.1
          ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
      · have hτeq : τ=a := le_antisymm hτbounds.2 (le_of_not_gt hτa)
        have hm : min a (τ+3*l0/4)=τ := by rw [hτeq]; exact min_eq_left (by linarith only [hl0])
        rw [hm]
        exact ih
  simpa only [c3RestartTime_reaches (a := a) (l0 := l0) ha hl0] using hiter (Nat.ceil (4*a/(3*l0)))

/-- Graph node C3-UPG, consumed clauses (i)–(ii):
the scalar lies in the source X3 class and both geometric top Holder
seminorms are finite on the full closed triangle. -/
theorem c3Upg_regular_and_X3 {Λ α R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haR : a ≤ 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D) (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ContDiffOn ℝ 3 Ω (centreTriangle 0 a) ∧
    ContDiffOn ℝ 4 r (centreTriangle 0 a) ∧
    ContDiffOn ℝ 3 φ (centreTriangle 0 a) ∧
    _root_.CriticalCollapse.Inv.MemX3Alpha α 0 a (pullbackRhoT φ) ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
  obtain ⟨ho,hr,hp,hwp,hhr,hhw⟩ := c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  exact ⟨ho,hr,hp,memX3_of_tracked hα ha hp hwp,hhr,hhw⟩

end CriticalCollapse.Cxt273
