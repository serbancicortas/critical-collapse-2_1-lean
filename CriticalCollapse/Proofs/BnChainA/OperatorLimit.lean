module

public import CriticalCollapse.Proofs.BnChainA.KernelLimit
public import CriticalCollapse.Proofs.Bnc04e.Forcing
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b Bnc04d Bnc04e
universe u

/-- Graph node BNC09-Rp-LOC#limit-c3, block assembly
: convergence of the four characteristic
rows gives norm convergence of the actual block operator on the
same product Banach space, in the source order ((T2,T3),(T1,T0)). -/
theorem bnc09RpLoc_block_operator_limit
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Pn Qn Cn Dn : ℕ → E →L[ℝ] E} {P Q C D : E →L[ℝ] E}
    (hP : Tendsto Pn atTop (𝓝 P)) (hQ : Tendsto Qn atTop (𝓝 Q))
    (hC : Tendsto Cn atTop (𝓝 C)) (hD : Tendsto Dn atTop (𝓝 D)) :
    Tendsto (fun n => thirdBlock (thirdLoop (Pn n) (Qn n)) (Cn n) (Dn n)) atTop
      (𝓝 (thirdBlock (thirdLoop P Q) C D)) := by
  have hprod {A B F : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {an : ℕ → A →L[ℝ] B} {bn : ℕ → A →L[ℝ] F}
      {a : A →L[ℝ] B} {b : A →L[ℝ] F}
      (ha : Tendsto an atTop (𝓝 a)) (hb : Tendsto bn atTop (𝓝 b)) :
      Tendsto (fun n => (an n).prod (bn n)) atTop (𝓝 (a.prod b)) := by
    exact ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := A) (F := B) (G := F) ℝ).continuous.tendsto
      (a,b)).comp (ha.prodMk_nhds hb)
  have hcomp {A B F : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {an : ℕ → B →L[ℝ] F} {a : B →L[ℝ] F}
      (ha : Tendsto an atTop (𝓝 a)) (L : A →L[ℝ] B) :
      Tendsto (fun n => (an n).comp L) atTop (𝓝 (a.comp L)) := by
    have hh : Continuous (fun T : B →L[ℝ] F => T.comp L) :=
      continuous_id.clm_comp continuous_const
    exact (hh.tendsto a).comp ha
  have hloop := hprod (hcomp hP (ContinuousLinearMap.snd ℝ E E))
    (hcomp hQ (ContinuousLinearMap.fst ℝ E E))
  exact hprod
    (hcomp hloop (ContinuousLinearMap.fst ℝ (E × E) (E × E)))
    (hprod (hcomp hC ((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.fst ℝ (E × E) (E × E))))
      (hcomp hD ((ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ (E × E) (E × E)))))

/-- Graph node BNC09-Rp-LOC#limit-c3, actual operator convergence
: the actual radius C1 convergence
and common source slope geometry imply norm convergence of A_n to
the operator defined from the limit radius, with no operator-limit premise. -/
theorem bnc09RpLoc_actual_corner_operator_limit {c η M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η)) :
    Tendsto (fun n => borelCornerOperator hη (gn n)) atTop (𝓝 (borelCornerOperator hη gr)) := by
  exact bnc09RpLoc_block_operator_limit
    (bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad true (by norm_num) (by norm_num))
    (bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad false (by norm_num) (by norm_num))
    (bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad true (by norm_num) (by norm_num))
    (bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad true (by norm_num) (by norm_num))

/-- Graph node BNC09-Rp-LOC#limit-c3, multiplier convergence
: uniform convergence of pointwise
coefficients gives norm convergence of their actual bounded Borel
multiplication operators. -/
theorem bnc09RpLoc_borel_multiplier_limit {α : Type*} [MeasurableSpace α]
    {an : ℕ → α → ℝ} {a : α → ℝ}
    {An : ℕ → BorelFields α →L[ℝ] BorelFields α} {A : BorelFields α →L[ℝ] BorelFields α}
    (hn : ∀ n f x, An n f x = an n x*f x) (hA : ∀ f x, A f x = a x*f x)
    (ha : TendstoUniformly an a atTop) : Tendsto An atTop (𝓝 A) := by
  apply (tendsto_iff_norm_sub_tendsto_zero (f := An) (b := A)).mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformly_iff.mp ha (δ/2) (by positivity)] with n hnδ
  have hb : ‖An n-A‖ ≤ δ/2 := by
    apply (An n-A).opNorm_le_bound (by positivity)
    intro f
    apply lp.norm_le_of_forall_le (mul_nonneg (by positivity) (norm_nonneg f))
    intro p
    change |(An n f) p-(A f) p| ≤ δ/2*‖f‖
    rw [hn,hA,← sub_mul,abs_mul]
    have he := hnδ p
    rw [Real.dist_eq] at he
    exact mul_le_mul (by simpa only [abs_sub_comm] using he.le)
      (bnc0904_borel_eval_bound f p) (abs_nonneg _) (by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (An n-A))]
  linarith

/-- Graph node BNC09-Rp-LOC#limit-c3, reciprocal coefficient limit
: the common positive source slope lower bound
makes reciprocal slope convergence uniform on the whole closed domain. -/
theorem bnc09RpLoc_reciprocal_uniform_limit {α : Type*} {S : Set α} {m : ℝ}
    (hm : 0 < m) {an : ℕ → α → ℝ} {a : α → ℝ}
    (han : ∀ n x, x ∈ S → m ≤ an n x) (hal : ∀ x ∈ S, m ≤ a x)
    (ha : TendstoUniformlyOn an a atTop S) :
    TendstoUniformlyOn (fun n x => (an n x)⁻¹) (fun x => (a x)⁻¹) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have htol : 0 < δ*m^2 := mul_pos hδ (sq_pos_of_pos hm)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha (δ*m^2) htol] with n hn x hx
  have hnx : 0 < an n x := hm.trans_le (han n x hx)
  have hax : 0 < a x := hm.trans_le (hal x hx)
  have he := hn x hx
  rw [Real.dist_eq] at he ⊢
  have hid : (a x)⁻¹-(an n x)⁻¹ = (an n x-a x)/(a x*an n x) := by
    field_simp
  rw [hid,abs_div,abs_of_pos (mul_pos hax hnx)]
  apply (div_lt_iff₀ (mul_pos hax hnx)).mpr
  have hlo : m^2 ≤ a x*an n x := by nlinarith [han n x hx,hal x hx]
  have he' : |an n x-a x| < δ*m^2 := by simpa only [abs_sub_comm] using he
  exact he'.trans_le (mul_le_mul_of_nonneg_left hlo hδ.le)

/-- Graph node BNC09-Rp-LOC#limit-c3, composition passage
: two operator norm limits compose on the same
Banach carrier. -/
theorem bnc09RpLoc_composition_operator_limit
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {An Bn : ℕ → E →L[ℝ] E} {A B : E →L[ℝ] E}
    (hA : Tendsto An atTop (𝓝 A)) (hB : Tendsto Bn atTop (𝓝 B)) :
    Tendsto (fun n => (An n).comp (Bn n)) atTop (𝓝 (A.comp B)) := by
  have hcomp : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact (hcomp.tendsto (A,B)).comp (hA.prodMk_nhds hB)

/-- Graph node BNC09-Rp-LOC#limit-c3, actual unweighted source rows
: C1 radius convergence gives norm
convergence of the ordinary L_ij source integrals, including q=1. -/
theorem bnc09RpLoc_actual_source_row_limit {c η M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r (1/4) M)
    (gn : ∀ n, CornerGeometry c η (rn n) (1/4) M)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (bncQuadrant c η))
      (fderivWithin ℝ r (bncQuadrant c η)) atTop (bncQuadrant c η))
    (vertical : Bool) (hq : 0 < q) :
    Tendsto (fun n => borelSourceRow hη (gn n) vertical hq) atTop
      (𝓝 (borelSourceRow hη gr vertical hq)) := by
  have hlower (g : ℝ × ℝ → ℝ) (hg : CornerGeometry c η g (1/4) M) :
      ∀ p ∈ bncQuadrant c η, (1:ℝ)/4 ≤ crossSlope c η g vertical p := by
    intro p hp
    cases vertical
    · exact (hg.slopes p hp).2.2.1
    · exact (hg.slopes p hp).1
  have hInv := bnc09RpLoc_reciprocal_uniform_limit (by norm_num : (0:ℝ)<1/4)
    (fun n => hlower (rn n) (gn n)) (hlower r gr)
    (bnc09RpLoc_crossSlope_uniform_limit hgrad vertical)
  have hInv' : TendstoUniformly
      (fun n (p : bncPuncturedQuadrant c η) => (crossSlope c η (rn n) vertical p)⁻¹)
      (fun p => (crossSlope c η r vertical p)⁻¹) atTop := by
    apply tendstoUniformlyOn_univ.mp
    exact (hInv.comp (fun p : bncPuncturedQuadrant c η => p.val)).mono
      (fun p _ => p.property.1)
  have hDivide : Tendsto (fun n => borelDivideSlope hη (gn n) vertical) atTop
      (𝓝 (borelDivideSlope hη gr vertical)) := by
    apply bnc09RpLoc_borel_multiplier_limit
      (α := bncPuncturedQuadrant c η)
      (an := fun n p => (crossSlope c η (rn n) vertical p)⁻¹)
      (a := fun p => (crossSlope c η r vertical p)⁻¹)
      (An := fun n => borelDivideSlope hη (gn n) vertical)
      (A := borelDivideSlope hη gr vertical)
    · intro n f p
      rfl
    · intro f p
      rfl
    · exact hInv'
  have hRow := bnc09RpLoc_actual_borel_row_limit hη gr gn hgrad vertical hq
    (by norm_num : (0:ℝ) ≤ 1)
  change Tendsto (fun n => (borelRow hη (gn n) vertical hq (by norm_num : (0:ℝ)≤1)).comp
    (borelDivideSlope hη (gn n) vertical)) atTop
    (𝓝 ((borelRow hη gr vertical hq (by norm_num : (0:ℝ)≤1)).comp (borelDivideSlope hη gr vertical)))
  exact bnc09RpLoc_composition_operator_limit hRow hDivide

end CriticalCollapse.BnChainA
