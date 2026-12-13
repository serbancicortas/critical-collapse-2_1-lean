module

public import CriticalCollapse.Proofs.BnChainA.OperatorLimit
public import CriticalCollapse.Proofs.BnChainD.CornerConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc04b Bnc04c Bnc04d Bnc04e

/-- : the actual
second-order homogeneous loop on (M,Q1), using the r^(3/2) vertical
row and r^(1/2) horizontal row. The carrier is pointwise bounded Borel
fields on the punctured quadrant. -/
noncomputable def bnc0906SecondOperator {c η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) :
    (QuadrantBorel c η × QuadrantBorel c η) →L[ℝ] (QuadrantBorel c η × QuadrantBorel c η) :=
  thirdLoop (borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num))
    (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))

/-- Graph node BNC09-06: operator norm
convergence is preserved by the two-row off-diagonal loop. -/
theorem bnc0906_loop_operator_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Pn Qn : ℕ → E →L[ℝ] E} {P Q : E →L[ℝ] E}
    (hP : Tendsto Pn atTop (𝓝 P)) (hQ : Tendsto Qn atTop (𝓝 Q)) :
    Tendsto (fun n => thirdLoop (Pn n) (Qn n)) atTop (𝓝 (thirdLoop P Q)) := by
  have hcomp (L : (E × E) →L[ℝ] E) : Continuous (fun T : E →L[ℝ] E => T.comp L) :=
    continuous_id.clm_comp continuous_const
  have hp : Tendsto (fun n => (Pn n).comp (ContinuousLinearMap.snd ℝ E E)) atTop
      (𝓝 (P.comp (ContinuousLinearMap.snd ℝ E E))) :=
    ((hcomp (ContinuousLinearMap.snd ℝ E E)).tendsto P).comp hP
  have hq : Tendsto (fun n => (Qn n).comp (ContinuousLinearMap.fst ℝ E E)) atTop
      (𝓝 (Q.comp (ContinuousLinearMap.fst ℝ E E))) :=
    ((hcomp (ContinuousLinearMap.fst ℝ E E)).tendsto Q).comp hQ
  exact ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E × E) (F := E) (G := E) ℝ).continuous.tendsto
    _).comp (hp.prodMk_nhds hq)

/-- Graph node BNC09-06: C1 radius convergence
implies operator-norm convergence of the ACTUAL second-order loop,
including the singular corner kernels. No operator-convergence premise
is assumed. The q=3 and q=1 rows have precisely the source exponents. -/
theorem bnc0906_actual_second_operator_limit {c η M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η)) :
    Tendsto (fun n => bnc0906SecondOperator hη (gn n)) atTop
      (𝓝 (bnc0906SecondOperator hη gr)) := by
  exact bnc0906_loop_operator_limit
    (BnChainA.bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad true
      (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)≤1))
    (BnChainA.bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad false
      (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤3))

/-- Graph node BNC09-06: the actual second-order
loop has the source one-step bound 3c_theta, where c_theta=M/m.
The two individual row bounds are c_theta/3 and 3c_theta. -/
theorem bnc0906_actual_second_operator_bound {c η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) :
    ‖bnc0906SecondOperator hη g‖ ≤ 3*(M/m) := by
  have hratio := bnc0904_slope_ratio_nonneg hη g
  have hP := bnc0904_borelRow_norm hη g true (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)≤1)
  have hQ := bnc0904_borelRow_norm hη g false (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤3)
  simp only [one_mul,div_one] at hP hQ
  apply (bnc0906SecondOperator hη g).opNorm_le_bound (by positivity)
  intro z
  change ‖(borelRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) z.2,
    borelRow hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) z.1)‖ ≤ 3*(M/m)*‖z‖
  apply norm_prod_le_iff.mpr
  constructor
  · calc
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M/m/3)*‖z‖ := mul_le_mul hP (norm_snd_le z) (norm_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : M/m/3 ≤ 3*(M/m)) (norm_nonneg _)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hQ (norm_fst_le z) (norm_nonneg _) (by positivity))

/-- Graph node BNC09-06: actual radius-gradient
convergence, forcing convergence and the AXC2b two-step bound imply
convergence of the actual pointwise second-jet fixed points. The
operator-norm convergence and one-step bound are proved internally. -/
theorem bnc0906_actual_second_jet_limit {c η M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    {bn Zn : ℕ → QuadrantBorel c η × QuadrantBorel c η}
    {b Z : QuadrantBorel c η × QuadrantBorel c η}
    (htwo : ∀ n, ‖bnc0906SecondOperator hη (gn n)^2‖ ≤ 1/2)
    (hb : Tendsto bn atTop (𝓝 b))
    (hZ : Z=bnc0906SecondOperator hη gr Z+b)
    (hZn : ∀ n, Zn n=bnc0906SecondOperator hη (gn n) (Zn n)+bn n) :
    (∀ n, IsUnit (1-bnc0906SecondOperator hη (gn n)) ∧
      ‖Ring.inverse (1-bnc0906SecondOperator hη (gn n))‖ ≤ 2*(1+3*(M/(1/4)))) ∧
    (∀ n, Zn n-Z = Ring.inverse (1-bnc0906SecondOperator hη (gn n))
      ((bnc0906SecondOperator hη (gn n)-bnc0906SecondOperator hη gr) Z+bn n-b)) ∧
    Tendsto Zn atTop (𝓝 Z) :=
  bnc0906_second_jet_resolvent (fun n => bnc0906_actual_second_operator_bound hη (gn n))
    htwo (bnc0906_actual_second_operator_limit hη gr gn hgrad) hb hZ hZn

/-- Graph node BNC09-06: retain the original
source slope ratio M/m (rather than enlarging it to the quarter lower
bound) when taking the actual second-operator limit. -/
theorem bnc0906_actual_second_operator_limit_of_lower {c η m M : ℝ} (hη : 0 < η)
    (hm : (1:ℝ)/4 ≤ m) {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m M) (gn : ∀ n, CornerGeometry c η (rn n) m M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η)) :
    Tendsto (fun n => bnc0906SecondOperator hη (gn n)) atTop
      (𝓝 (bnc0906SecondOperator hη gr)) := by
  have lower {f : ℝ × ℝ → ℝ} (g : CornerGeometry c η f m M) :
      CornerGeometry c η f (1/4) M := by
    refine ⟨g.regular,g.corner,by norm_num,?_⟩
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := g.slopes p hp
    exact ⟨hm.trans h1,h2,hm.trans h3,h4⟩
  exact bnc0906_actual_second_operator_limit hη (lower gr) (fun n => lower (gn n)) hgrad

/-- Graph node BNC09-06: actual second-jet
stability with the EXACT source ratio c_theta=M/m and the exact
2(1+3c_theta) resolvent bound. The original geometry is retained in
the norm estimates; its quarter relaxation is used only for convergence. -/
theorem bnc0906_actual_second_jet_limit_of_lower {c η m M : ℝ} (hη : 0 < η)
    (hm : (1:ℝ)/4 ≤ m) {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r m M) (gn : ∀ n, CornerGeometry c η (rn n) m M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    {bn Zn : ℕ → QuadrantBorel c η × QuadrantBorel c η}
    {b Z : QuadrantBorel c η × QuadrantBorel c η}
    (htwo : ∀ n, ‖bnc0906SecondOperator hη (gn n)^2‖ ≤ 1/2)
    (hb : Tendsto bn atTop (𝓝 b))
    (hZ : Z=bnc0906SecondOperator hη gr Z+b)
    (hZn : ∀ n, Zn n=bnc0906SecondOperator hη (gn n) (Zn n)+bn n) :
    (∀ n, IsUnit (1-bnc0906SecondOperator hη (gn n)) ∧
      ‖Ring.inverse (1-bnc0906SecondOperator hη (gn n))‖ ≤ 2*(1+3*(M/m))) ∧
    (∀ n, Zn n-Z = Ring.inverse (1-bnc0906SecondOperator hη (gn n))
      ((bnc0906SecondOperator hη (gn n)-bnc0906SecondOperator hη gr) Z+bn n-b)) ∧
    Tendsto Zn atTop (𝓝 Z) :=
  bnc0906_second_jet_resolvent (fun n => bnc0906_actual_second_operator_bound hη (gn n))
    htwo (bnc0906_actual_second_operator_limit_of_lower hη hm gr gn hgrad) hb hZ hZn

end CriticalCollapse.BnChainD
