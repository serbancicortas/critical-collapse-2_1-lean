module

public import CriticalCollapse.Proofs.BnChainD.Compactness

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#compactness:
a single coherent diagonal limit exists when regularity and jet bounds
hold only eventually on each compact set. Each compact set has its
own initial index, as required for the moving polygons. No uniform
index over the whole exhaustion or regularity of early terms is assumed.
The finite-dimensional value space can contain all three fields' jets. -/
theorem bnc05_diagonal_ascoli_eventually {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : ℕ → Set X} (hK : ∀ m, IsCompact (K m)) {f : ℕ → X → E}
    (h : ∀ m, ∃ (N : ℕ) (C L : ℝ), 0 ≤ L ∧ ∀ n ≥ N,
      ContinuousOn (f n) (K m) ∧
      (∀ x ∈ K m, ‖f n x‖ ≤ C) ∧
      ∀ x ∈ K m, ∀ y ∈ K m, dist (f n x) (f n y) ≤ L*dist x y) :
    ∃ (σ : ℕ → ℕ) (q : X → E), StrictMono σ ∧
      (∀ m, ContinuousOn q (K m)) ∧
      ∀ m, TendstoUniformlyOn (fun n => f (σ n)) q atTop (K m) := by
  classical
  choose N C L hL hN using h
  have (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hK m)
  let F (m n : ℕ) : BoundedContinuousFunction (K m) E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨(fun x => if N m ≤ n then f n x else 0), by
        by_cases hn : N m ≤ n
        · exact ((hN m n hn).1.domRestrict).congr (fun x => by simp only [Set.domRestrict_apply,ite_eq_left hn])
        · simpa only [ite_eq_right hn] using (continuous_const : Continuous (fun _ : K m => (0:E)))⟩
  have hF (m n : ℕ) (x : K m) :
      F m n x = if N m ≤ n then f n x else 0 := rfl
  have hcomp (m : ℕ) : IsCompact (closure (range (F m))) := by
    have hLip (n : ℕ) (x y : K m) : dist (F m n x) (F m n y) ≤ L m*dist x y := by
      by_cases hn : N m ≤ n
      · simpa only [hF,ite_eq_left hn,Subtype.dist_eq] using
          (hN m n hn).2.2 x x.2 y y.2
      · simp only [hF,ite_eq_right hn,dist_self]
        exact mul_nonneg (hL m) dist_nonneg
    have heF : Equicontinuous (fun n (x : K m) => F m n x) := by
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hLm : 0 ≤ L m := hL m
      have hδ : 0 < ε/(L m+1) := by positivity
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy n
      have he := (lt_div_iff₀ (show 0 < L m+1 by positivity)).mp hy
      have hh := hLip n x y
      have hd : 0 ≤ dist y x := dist_nonneg
      rw [dist_comm x y] at hh
      nlinarith
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:E) (max (C m) 0))
      (isCompact_closedBall _ _) (range (F m))
    · rintro g x ⟨n,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,hF]
      split_ifs with hn
      · exact ((hN m n hn).2.1 x x.2).trans (le_max_left _ _)
      · simpa only [norm_zero] using le_max_right (C m) 0
    · have hh := heF.comp (fun g : range (F m) => Classical.choose g.2)
      convert hh using 2 with g
      funext x
      exact (DFunLike.congr_fun (Classical.choose_spec g.2) x).symm
  have hprod : IsCompact (Set.pi univ (fun m => closure (range (F m)))) :=
    isCompact_univ_pi hcomp
  obtain ⟨G,hG,σ,hσ,hlim⟩ := hprod.tendsto_subseq
    (x := fun n m => F m n) (fun n => by
      intro m _
      exact subset_closure ⟨n,rfl⟩)
  have hlimm (m : ℕ) : Tendsto (fun n => F m (σ n)) atTop (𝓝 (G m)) :=
    (continuous_apply m).tendsto _ |>.comp hlim
  have hul (m : ℕ) : TendstoUniformlyOn (fun n => f (σ n))
      (fun x => if hx : x ∈ K m then G m ⟨x,hx⟩ else 0) atTop (K m) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hlimm m) ε hε,
      hσ.tendsto_atTop.eventually (eventually_ge_atTop (N m))] with n hn htail x hx
    have hp := BoundedContinuousFunction.dist_coe_le_dist
      (f := G m) (g := F m (σ n)) ⟨x,hx⟩
    simpa only [dite_eq_left hx,hF,ite_eq_left htail] using
      hp.trans_lt (by simpa only [dist_comm] using hn)
  have hcompat (i j : ℕ) (x : X) (hi : x ∈ K i) (hj : x ∈ K j) :
      G i ⟨x,hi⟩ = G j ⟨x,hj⟩ := by
    have hl₁ := (hul i).tendsto_at hi
    have hl₂ := (hul j).tendsto_at hj
    simp only [dite_eq_left hi,dite_eq_left hj] at hl₁ hl₂
    exact tendsto_nhds_unique hl₁ hl₂
  let q (x : X) : E := if hx : ∃ m, x ∈ K m then
    G (Classical.choose hx) ⟨x,Classical.choose_spec hx⟩ else 0
  have hq (m : ℕ) (x : X) (hx : x ∈ K m) : q x = G m ⟨x,hx⟩ := by
    have hx' : ∃ j, x ∈ K j := ⟨m,hx⟩
    dsimp only [q]
    rw [dite_eq_left hx']
    exact hcompat _ _ x (Classical.choose_spec hx') hx
  refine ⟨σ,q,hσ,?_,?_⟩
  · intro m
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (fun x : K m => q x) = G m := by funext x; exact hq m x x.2
    change Continuous (fun x : K m => q x)
    rw [heq]
    exact (G m).continuous
  · intro m
    apply (hul m).congr_right
    intro x hx
    simp only [dite_eq_left hx,hq m x hx]

end CriticalCollapse.BnChainD
