module

public import CriticalCollapse.Proofs.Defs146.Axc2bKernels
public import CriticalCollapse.Proofs.Bnc04d.Forcing

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): a contraction
of the two-step map gives a unique coupled solution and its back-substitution.
This is the Banach-space algebra step; actual kernel bounds are proved separately. -/
theorem gtCtAxc2b_solve_coupled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A B C : E →L[ℝ] E) (h : ‖A.comp B‖ < 1) (bM bQ bP : E) :
    ∃! Z : E × E × E,
      Z.1 = A Z.2.1 + bM ∧ Z.2.1 = B Z.1 + bQ ∧ Z.2.2 = C Z.1 + bP := by
  let T := A.comp B
  let R := Ring.inverse (1-T)
  have hu : IsUnit (1-T) := isUnit_one_sub_of_norm_lt_one h
  have hl : (1-T)*R=1 := Ring.mul_inverse_cancel (1-T) hu
  have hr : R*(1-T)=1 := Ring.inverse_mul_cancel (1-T) hu
  let m := R (A bQ+bM)
  have hm : m = A (B m+bQ)+bM := by
    have he := congrArg (fun L : E →L[ℝ] E => L (A bQ+bM)) hl
    change m-A (B m)=A bQ+bM at he
    rw [map_add]
    calc
      m = (m-A (B m))+A (B m) := by abel
      _ = (A bQ+bM)+A (B m) := by rw [he]
      _ = A (B m)+A bQ+bM := by abel
  refine ⟨(m,B m+bQ,C m+bP),⟨hm,rfl,rfl⟩,?_⟩
  rintro ⟨m',q',p'⟩ ⟨hm',hq',hp'⟩
  have hid : m'-T m'=A bQ+bM := by
    rw [hq',map_add] at hm'
    dsimp only [T,ContinuousLinearMap.comp_apply]
    calc
      m'-A (B m') = (A (B m')+A bQ+bM)-A (B m') :=
        congrArg (fun z => z-A (B m')) hm'
      _ = A bQ+bM := by abel
  have hmEq : m'=m := by
    have he := congrArg (fun L : E →L[ℝ] E => L m') hr
    change R (m'-T m')=m' at he
    rw [hid] at he
    exact he.symm
  apply Prod.ext hmEq
  apply Prod.ext
  · simpa only [hmEq] using hq'
  · simpa only [hmEq] using hp'

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): the
bounded extended-kernel system has exactly one (M,Q1,P1), including the
source edge weights and l1/l2 forcing signs. This does not yet identify
the solution as a classical transport field; that regularity is a separate step. -/
theorem gtCtAxc2b_bounded_extended_system {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (eM eQ eP L1 L2 : QuadrantFields uEdge η) :
    ∃! Z : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
      Z.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.2.1 +
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2 ∧
      Z.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2 ∧
      Z.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1 := by
  have h := (gtCtAxc2b_twoStep_norm hη g).trans_lt hsmall
  convert gtCtAxc2b_solve_coupled
    (geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num))
    (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))
    (geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)) h
    (edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM +
      sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2)
    (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
      sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2)
    (edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
      sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) using 1;
    simp only [add_assoc,sub_eq_add_neg]

end CriticalCollapse.Defs146
