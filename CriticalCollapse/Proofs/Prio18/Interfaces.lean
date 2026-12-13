module

public import CriticalCollapse.Proofs.BnChainA.DataContinuity
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.CoordV

@[expose] public section
namespace CriticalCollapse.Prio18
open Set

/-- Graph node BNC-02(v) (manuscript
L.2389–2391, L.2494, L.2634): both actual matching interfaces are
continuous on every admissible compact parameter interval. -/
theorem bnc02_interfaces {c Λ a b : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0)
    (ha : 0 < a) (hb : b < 1) (n : ℕ) :
    ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) ∧
    ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*c) Λ (Elem.uEps ε)))
      (Icc a b) := by
  have he : ∀ ε ∈ Icc a b, (1-ε)*c ≠ 0 := by
    intro ε hε
    exact mul_ne_zero (by linarith [hε.2]) hc
  have hu : ContinuousOn (fun ε => |Elem.uEps ε|) (Icc a b) :=
    (Elem.bn01_continuousOn.mono (fun ε hε => ha.trans_le hε.1)).abs
  have hpow : ContinuousOn (fun ε =>
      |Elem.uEps ε| ^ (1 + alphaC ((1-ε)*c) / ((1-ε)*c)^2)) (Icc a b) := by
    apply hu.rpow
    · unfold alphaC
      exact continuousOn_const.add
        ((by fun_prop : ContinuousOn (fun ε : ℝ =>
          (((1-ε)*c)^2)*((((1-ε)*c)^2)+1)) (Icc a b)).div
          (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε)))
    · intro ε hε
      exact Or.inl (abs_pos.mpr (Elem.uEps_neg (ha.trans_le hε.1)).ne).ne'
  have hz : ContinuousOn (fun ε => zC ((1-ε)*c)) (Icc a b) := by
    unfold zC
    exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      (fun ε hε => mul_ne_zero (by norm_num) (pow_ne_zero 2 (he ε hε))))
  have hq : ContinuousOn (fun ε => 1 / ((1-ε)*c)^2) (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε))
  have hv : ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) := by
    unfold vCurve
    exact (((continuousOn_const.rpow hz (by intro ε hε; left; norm_num)).mul
      (continuousOn_const.rpow hq (fun ε hε => Or.inl (abs_ne_zero.mpr hΛ)))).mul hpow).neg
  refine ⟨hv, ?_⟩
  unfold coordV
  exact (hv.abs.rpow_const (fun ε hε => Or.inr (by positivity))).neg

end CriticalCollapse.Prio18
