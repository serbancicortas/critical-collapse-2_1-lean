module

public import CriticalCollapse.Proofs.CextO3.C3FiniteRestart
public import CriticalCollapse.Proofs.CextO2.Iteration
public import CriticalCollapse.Proofs.Cxt273.TrackedCover

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt CextO2 CextO3 Loc4b
open scoped ENNReal BigOperators

/-- Graph node C3-UPG(iv), finite affine iteration: a uniform affine step on the actual fixed restart schedule
gives the explicit geometric-sum bound after ceil(4a/(3l0)) steps.
The step bound remains an analytic predecessor output, not a new
hypothesis on the C3-UPG root. The argument includes capped steps. -/
theorem c3Upg_affineIteration_of_step {a l0 A B b : ℝ} {T : ℝ → ℝ≥0∞}
    (hl0 : 0 < l0) (hl0a : l0 ≤ a) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hbase : T l0 ≤ ENNReal.ofReal b)
    (hstep : ∀ τ : ℝ, l0 ≤ τ → τ < a →
      T (min a (τ+3*l0/4)) ≤ ENNReal.ofReal B+ENNReal.ofReal A*T τ) :
    let N := Nat.ceil (4*a/(3*l0))
    T a ≤ ENNReal.ofReal (A^N*b+B*∑ k ∈ Finset.range N, A^k) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hnonneg := restartBound_nonneg hA0 hB hb
  have hmono := restartBound_mono hA hB hb
  have hiter : ∀ k : ℕ, T (c3RestartTime a l0 k) ≤ ENNReal.ofReal (restartBound A B b k) := by
    intro k
    induction k with
    | zero => simpa only [c3RestartTime,Nat.cast_zero,zero_mul,add_zero,min_eq_right hl0a,restartBound] using hbase
    | succ k ih =>
      have hτ := c3RestartTime_bounds hl0 hl0a k
      rw [c3RestartTime_step hl0 k]
      by_cases hτa : c3RestartTime a l0 k < a
      · calc
          T (min a (c3RestartTime a l0 k+3*l0/4)) ≤
              ENNReal.ofReal B+ENNReal.ofReal A*T (c3RestartTime a l0 k) := hstep _ hτ.1 hτa
          _ ≤ ENNReal.ofReal B+ENNReal.ofReal A*ENNReal.ofReal (restartBound A B b k) := by gcongr
          _ = ENNReal.ofReal (restartBound A B b (k+1)) := by
            rw [restartBound,ENNReal.ofReal_add hB (mul_nonneg hA0 (hnonneg k)),ENNReal.ofReal_mul hA0]
      · have heq : c3RestartTime a l0 k=a := le_antisymm hτ.2 (le_of_not_gt hτa)
        have hm : min a (c3RestartTime a l0 k+3*l0/4)=c3RestartTime a l0 k := by
          rw [heq]
          exact min_eq_left (by linarith only [hl0])
        rw [hm]
        exact ih.trans (ENNReal.ofReal_le_ofReal (hmono (Nat.le_succ k)))
  have h := hiter (Nat.ceil (4*a/(3*l0)))
  rw [c3RestartTime_reaches (hl0.trans_le hl0a) hl0,restartBound_eq] at h
  exact h

/-- Graph node C3-UPG(iv), actual tracked quantities: the same explicit finite affine bound applies directly to
the sum of the scalar weighted third, radius fourth and log-lapse third
seminorms on the entire closed triangle. No result predicate is defined. -/
theorem c3Upg_tracked_bound_of_affine_step {a l0 α A B b : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hl0 : 0 < l0) (hl0a : l0 ≤ a) (hA : 1 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hbase :
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 l0)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 l0)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 l0))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal b)
    (hstep : ∀ τ : ℝ, l0 ≤ τ → τ < a →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4))))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤
      ENNReal.ofReal B+ENNReal.ofReal A*(
        c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ)+
        c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r)+
        c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
          (pullbackRhoT (fun p => Real.log (Ω p))))) :
    let N := Nat.ceil (4*a/(3*l0))
    c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤
      ENNReal.ofReal (A^N*b+B*∑ k ∈ Finset.range N, A^k) := by
  exact c3Upg_affineIteration_of_step (T := fun t =>
    c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT φ)+
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT r)+
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 t))
      (pullbackRhoT (fun p => Real.log (Ω p)))) hl0 hl0a hA hB hb hbase hstep

end CriticalCollapse.Upg277
