module

public import CriticalCollapse.Proofs.Upg277.AffineIteration

@[expose] public section
namespace CriticalCollapse.Upg277
open scoped ENNReal BigOperators

/-- Graph node C3-UPG(iv), datum-retaining affine iteration
: adding the fixed original Y3 datum size to
the tracked sum absorbs its occurrence in every affine step. The
iteration coefficient and additive constant then remain low data;
the datum stays explicit in the geometric-sum base term. -/
theorem c3Upg_augmentedIteration {a l0 A Y b : ℝ} {T : ℝ → ℝ≥0∞}
    (hl0 : 0 < l0) (hl0a : l0 ≤ a) (hA : 1 ≤ A) (hY : 0 ≤ Y) (hb : 0 ≤ b)
    (hbase : T l0 ≤ ENNReal.ofReal b)
    (hfinite : ∀ t : ℝ, l0 ≤ t → t < a → T t < ⊤)
    (hstep : ∀ t : ℝ, l0 ≤ t → t < a →
      T (min a (t+3*l0/4)) ≤ ENNReal.ofReal (A*(1+Y+(T t).toReal))) :
    let N := Nat.ceil (4*a/(3*l0))
    T a ≤ ENNReal.ofReal ((A+1)^N*(Y+b)+A*∑ k ∈ Finset.range N, (A+1)^k) := by
  dsimp only
  let S := fun t => ENNReal.ofReal Y+T t
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA1 : 1 ≤ A+1 := by linarith only [hA]
  have hbaseS : S l0 ≤ ENNReal.ofReal (Y+b) := by
    exact (add_le_add le_rfl hbase).trans_eq (ENNReal.ofReal_add hY hb).symm
  have hstepS : ∀ t : ℝ, l0 ≤ t → t < a →
      S (min a (t+3*l0/4)) ≤ ENNReal.ofReal A+ENNReal.ofReal (A+1)*S t := by
    intro t ht hta
    have hT : T t < ⊤ := hfinite t ht hta
    have hreal : S t=ENNReal.ofReal (Y+(T t).toReal) := by
      change ENNReal.ofReal Y+T t=ENNReal.ofReal (Y+(T t).toReal)
      exact (congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal Y+x) (ENNReal.ofReal_toReal hT.ne).symm).trans
        (ENNReal.ofReal_add hY ENNReal.toReal_nonneg).symm
    calc S (min a (t+3*l0/4)) ≤ ENNReal.ofReal Y+ENNReal.ofReal (A*(1+Y+(T t).toReal)) :=
          add_le_add le_rfl (hstep t ht hta)
         _ = ENNReal.ofReal (Y+A*(1+Y+(T t).toReal)) := (ENNReal.ofReal_add hY (by positivity)).symm
         _ ≤ ENNReal.ofReal (A+(A+1)*(Y+(T t).toReal)) := ENNReal.ofReal_le_ofReal (by nlinarith only [ENNReal.toReal_nonneg (a := T t)])
         _ = ENNReal.ofReal A+ENNReal.ofReal (A+1)*S t := by
           rw [hreal,← ENNReal.ofReal_mul (by positivity : 0 ≤ A+1),← ENNReal.ofReal_add hA0 (by positivity)]
  have hout := c3Upg_affineIteration_of_step hl0 hl0a hA1 hA0 (add_nonneg hY hb) hbaseS hstepS
  exact (le_add_self : T a ≤ S a).trans hout

end CriticalCollapse.Upg277
