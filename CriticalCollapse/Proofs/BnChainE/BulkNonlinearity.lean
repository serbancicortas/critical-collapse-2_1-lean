module

public import CriticalCollapse.Proofs.BnChainE.BulkDifferential

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set
open scoped ContDiff

/-- The source wave nonlinearity F(X,p,q) for X=(r,omega,phi),
. The three entries are exactly the
radius, logarithmic lapse and scalar wave equations. -/
noncomputable def bndWaveF (Λ : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ℝ × ℝ × ℝ :=
  ((Λ/2)*Real.exp z.1.2.1*z.1.1,
    -z.2.1.2.2*z.2.2.2.2+(Λ/2)*Real.exp z.1.2.1,
    -(z.2.1.1*z.2.2.2.2+z.2.2.1*z.2.1.2.2)/(2*z.1.1))

/-- The source order-two incoming jet system G_U(W), with
W=(X,p,q,p_u,q_xi),. The second
entry is D_X F p + D_p F p_u + D_q F F, written as one Frechet
application on the source finite-dimensional jet space. -/
noncomputable def bndBulkGU (Λ : ℝ)
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let z := (w.1,w.2.1,w.2.2.1)
  let F := bndWaveF Λ z
  (F,fderiv ℝ (bndWaveF Λ) z (w.2.1,w.2.2.2.1,F))

/-- The source order-two outgoing jet system G_V(W),
. Its second entry is
D_X F q + D_p F F + D_q F q_xi. -/
noncomputable def bndBulkGV (Λ : ℝ)
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let z := (w.1,w.2.1,w.2.2.1)
  let F := bndWaveF Λ z
  (F,fderiv ℝ (bndWaveF Λ) z (w.2.2.1,F,w.2.2.2.2))

/-- Graph node BND-BULK.
The actual three-component wave nonlinearity is smooth wherever
r>0. This is proved from its formula rather than assumed. -/
theorem bndBulk_wave_smooth (Λ : ℝ) :
    ContDiffOn ℝ ∞ (bndWaveF Λ) {z | 0 < z.1.1} := by
  have hnum : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        -(z.2.1.1*z.2.2.2.2+z.2.2.1*z.2.1.2.2)) {z | 0 < z.1.1} := by fun_prop
  have hden : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => 2*z.1.1)
      {z | 0 < z.1.1} := by fun_prop
  have hthird := hnum.div hden (fun z hz => mul_ne_zero (by norm_num) (ne_of_gt hz))
  exact (by fun_prop : ContDiffOn ℝ ∞
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (Λ/2)*Real.exp z.1.2.1*z.1.1) {z | 0 < z.1.1}).prodMk
    ((by fun_prop : ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        -z.2.1.2.2*z.2.2.2.2+(Λ/2)*Real.exp z.1.2.1) {z | 0 < z.1.1}).prodMk hthird)

/-- Graph node BND-BULK.
Both actual order-two jet vector fields are smooth on r>0,
including their Frechet-derivative terms. -/
theorem bndBulk_system_smooth (Λ : ℝ) :
    ContDiffOn ℝ ∞ (bndBulkGU Λ) {w | 0 < w.1.1} ∧
      ContDiffOn ℝ ∞ (bndBulkGV Λ) {w | 0 < w.1.1} := by
  let S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := {z | 0 < z.1.1}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_fst.fst)
  have hF := bndBulk_wave_smooth Λ
  have hDF := hF.fderiv_of_isOpen hS (m := ∞) (by simp)
  let H := fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    (w.1,w.2.1,w.2.2.1)
  let T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {w | 0 < w.1.1}
  have hH : ContDiffOn ℝ ∞ H T := by fun_prop
  have hm : MapsTo H T S := fun _ hw => hw
  have hFc := hF.comp hH hm
  have hDFc := hDF.comp hH hm
  have hp : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.1) T := by fun_prop
  have hq : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.2.1) T := by fun_prop
  have hpp : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.2.2.1) T := by fun_prop
  have hqq : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w.2.2.2.2) T := by fun_prop
  exact ⟨hFc.prodMk (hDFc.clm_apply (hp.prodMk (hpp.prodMk hFc))),
    hFc.prodMk (hDFc.clm_apply (hq.prodMk (hFc.prodMk hqq)))⟩

/-- Graph node BND-BULK.
A smooth finite-dimensional vector field has a finite Lipschitz
constant on the source compact convex bootstrap set, a radius
half-space intersected with a closed ball. -/
theorem bndBulk_compact_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {rad : E →L[ℝ] ℝ} {G : E → F} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hG : ContDiffOn ℝ 1 G {w | 0 < rad w}) :
    ∃ L ≥ 0, ∀ w ∈ {w : E | r₀/2 ≤ rad w ∧ ‖w‖ ≤ R₀+1},
      ∀ z ∈ {w : E | r₀/2 ≤ rad w ∧ ‖w‖ ≤ R₀+1},
        ‖G w-G z‖ ≤ L*‖w-z‖ := by
  let K := {w : E | r₀/2 ≤ rad w ∧ ‖w‖ ≤ R₀+1}
  let O := {w : E | 0 < rad w}
  have hO : IsOpen O := isOpen_lt continuous_const rad.continuous
  have hKO : K ⊆ O := fun w hw => by dsimp [O]; linarith [hw.1]
  have hKc : IsCompact K := by
    have heq : K = Metric.closedBall 0 (R₀+1) ∩ {w : E | r₀/2 ≤ rad w} := by
      ext w
      simp only [K,mem_inter_iff,Metric.mem_closedBall,dist_zero_right,mem_ofPred_eq,and_comm]
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const rad.continuous)
  have hKv : Convex ℝ K := by
    have heq : K = {w : E | r₀/2 ≤ rad w} ∩ Metric.closedBall 0 (R₀+1) := by
      ext w
      simp [K,Metric.mem_closedBall,dist_zero_right]
    rw [heq]
    exact (convex_halfSpace_ge rad.toLinearMap.isLinear _).inter (convex_closedBall _ _)
  have hD : ContinuousOn (fderiv ℝ G) K :=
    (hG.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn.mono hKO
  obtain ⟨M,hM⟩ := hKc.exists_bound_of_continuousOn hD
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro w hw z hz
  exact hKv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => ((hG.differentiableOn one_ne_zero p (hKO hp)).differentiableAt (hO.mem_nhds (hKO hp))))
    (fun p hp => (hM p hp).trans (le_max_right _ _)) hz hw

end CriticalCollapse.BnChainE
