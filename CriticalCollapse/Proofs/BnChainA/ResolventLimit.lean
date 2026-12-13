module

public import CriticalCollapse.Proofs.BnChainA.PuncturedLimit
public import CriticalCollapse.Proofs.Bnc04e.Carrier
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3: the
limit affine system has a fixed point by the same loop bounds, and
the approximant fixed points converge to it. The limit fixed point
is constructed, with no assumption that it is already a derivative. -/
theorem bnc09RpLoc_resolvent_construct_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (An : ℕ → E →L[ℝ] E) (A : E →L[ℝ] E)
    (bn Zn : ℕ → E) (b : E) (C κ : ℝ) (m : ℕ)
    (hκ : κ < 1) (hAn : ∀ n, ‖An n‖ ≤ C) (hAnm : ∀ n, ‖An n^m‖ ≤ κ)
    (hA : Tendsto An atTop (𝓝 A)) (hb : Tendsto bn atTop (𝓝 b))
    (hZn : ∀ n, Zn n = An n (Zn n)+bn n) :
    ∃ Z : E, Z=A Z+b ∧ Tendsto Zn atTop (𝓝 Z) ∧
      (∀ n, Zn n-Z = Ring.inverse (1-An n) ((An n-A) Z+bn n-b)) := by
  obtain ⟨hAC,hAm⟩ := Elem.bnc09_04_loopBanach_limit_bounds An A C κ m hAn hAnm hA
  obtain ⟨B,hleft,_,_⟩ := Elem.bnc09_04_loopBanach_exists_inverse A C κ m hAC hAm hκ
  let Z := B b
  have hid : Z-A Z=b := by
    have he := congrArg (fun T : E →L[ℝ] E => T b) hleft
    simpa only [mul_apply_eq_comp,sub_apply,
      one_apply_eq_self,Z] using he
  have hZ : Z=A Z+b := by rw [← hid]; abel
  have he := Elem.bnc09_04_loopBanach_converge An A bn b Z Zn C κ m
    hκ hAn hAnm hA hb hZ hZn
  exact ⟨Z,hZ,he.2,he.1⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, pointwise Banach carrier
: convergence in the bounded Borel
supremum norm is uniform convergence of the actual representatives.
The carrier is pointwise, with no almost-everywhere quotient. -/
theorem bnc09RpLoc_borel_norm_uniform_limit
    {α : Type*} [MeasurableSpace α] {Zn : ℕ → BorelFields α} {Z : BorelFields α}
    (hZ : Tendsto Zn atTop (𝓝 Z)) :
    TendstoUniformly (fun n x => Zn n x) (fun x => Z x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hZ δ hδ] with n hn x
  have he := bnc0904_borel_eval_bound (Zn n-Z) x
  change ‖Zn n x-Z x‖ ≤ ‖Zn n-Z‖ at he
  rw [Real.dist_eq,abs_sub_comm]
  rw [dist_eq_norm] at hn
  exact he.trans_lt hn

/-- Graph node BNC09-Rp-LOC#limit-c3, passage through the corner
: norm convergence of the actual Borel third
jets gives a continuous uniform limit of their original continuous
representatives on the entire closed quadrant, including the corner. -/
theorem bnc09RpLoc_borel_closed_limit
    {c η : ℝ} (hη : 0 < η)
    {Zn : ℕ → QuadrantBorel c η} {Z : QuadrantBorel c η}
    {f : ℕ → (ℝ × ℝ) → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Bnc181.bnc09Quadrant c η))
    (hrep : ∀ n, ∀ p : Bnc04b.bncPuncturedQuadrant c η, f n p=Zn n p)
    (hZ : Tendsto Zn atTop (𝓝 Z)) :
    ∃ g : (ℝ × ℝ) → ℝ,
      TendstoUniformlyOn f g atTop (Bnc181.bnc09Quadrant c η) ∧
      ContinuousOn g (Bnc181.bnc09Quadrant c η) ∧
      ∀ p : Bnc04b.bncPuncturedQuadrant c η, g p=Z p := by
  have hu : TendstoUniformlyOn f (zeroExtend Z) atTop
      (Bnc181.bnc09Quadrant c η \ {(c,c)}) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    have he := Metric.tendstoUniformly_iff.mp (bnc09RpLoc_borel_norm_uniform_limit hZ) δ hδ
    filter_upwards [he] with n hn p hp
    let q : Bnc04b.bncPuncturedQuadrant c η := ⟨p,hp⟩
    have hq := hn q
    simpa only [← hrep n q,← bnc0904_zeroExtend_coe Z q] using hq
  obtain ⟨g,hg,hgc⟩ := bnc09RpLoc_continuous_limit_including_corner hη hf hu.uniformCauchySeqOn
  refine ⟨g,hg,hgc,?_⟩
  intro p
  have h₁ := hg.tendsto_at p.property.1
  have h₂ := hu.tendsto_at p.property
  have heq : g p=zeroExtend Z p := tendsto_nhds_unique h₁ h₂
  exact heq.trans (bnc0904_zeroExtend_coe Z p)

end CriticalCollapse.BnChainA
