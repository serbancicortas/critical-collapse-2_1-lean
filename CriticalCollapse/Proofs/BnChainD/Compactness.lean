module

public import CriticalCollapse.Proofs.Ext154.Basic
public import CriticalCollapse.Proofs.Loc4Thm171.Compactness

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#compactness, diagonal Arzela–Ascoli step
: a bounded equicontinuous sequence on
each member of an increasing compact exhaustion has one subsequence
converging uniformly on every member to one continuous limit. The
value space may be the finite product of all jets through order two. -/
theorem bnc05_diagonal_ascoli {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : ℕ → Set X} (hK : ∀ m, IsCompact (K m))
    {f : ℕ → X → E}
    (hf : ∀ n m, ContinuousOn (f n) (K m))
    (hb : ∀ m, ∃ C : ℝ, ∀ n, ∀ x ∈ K m, ‖f n x‖ ≤ C)
    (he : ∀ m, ∀ x ∈ K m, ∀ ε > 0, ∃ δ > 0,
      ∀ n, ∀ y ∈ K m, dist y x < δ → dist (f n y) (f n x) < ε) :
    ∃ (σ : ℕ → ℕ) (q : X → E), StrictMono σ ∧
      (∀ m, ContinuousOn q (K m)) ∧
      ∀ m, TendstoUniformlyOn (fun n => f (σ n)) q atTop (K m) := by
  classical
  have (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hK m)
  let F (m n : ℕ) : BoundedContinuousFunction (K m) E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f n x, (hf n m).domRestrict⟩
  have hF (m n : ℕ) (x : K m) : F m n x = f n x := rfl
  have hcomp (m : ℕ) : IsCompact (closure (range (F m))) := by
    obtain ⟨C,hC⟩ := hb m
    have heF : Equicontinuous (fun n (x : K m) => F m n x) := by
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      obtain ⟨δ,hδ,hd⟩ := he m x x.2 ε hε
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      intro n
      rw [dist_comm]
      exact hd n y y.2 hy
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:E) C)
      (isCompact_closedBall _ _) (range (F m))
    · rintro g x ⟨n,rfl⟩
      simpa only [hF, Metric.mem_closedBall, dist_zero_right] using hC n x x.2
    · have h := heF.comp (fun g : range (F m) => Classical.choose g.2)
      convert h using 2 with g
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
    filter_upwards [Metric.tendsto_nhds.mp (hlimm m) ε hε] with n hn x hx
    have hp := BoundedContinuousFunction.dist_coe_le_dist (f := G m) (g := F m (σ n)) ⟨x,hx⟩
    simpa only [dite_eq_left hx,hF] using hp.trans_lt (by simpa only [dist_comm] using hn)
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
    have heq : (fun x : K m => q x) = G m := by
      funext x
      exact hq m x x.2
    change Continuous (fun x : K m => q x)
    rw [heq]
    exact (G m).continuous
  · intro m
    apply (hul m).congr_right
    intro x hx
    simp only [dite_eq_left hx,hq m x hx]

/-- Graph node BNC-05#compactness, actual local C² extraction
: on each compact convex exhaustion
member the C³ bounds give one common subsequence of all three
fields, whose limits are actual classical C² functions with
convergence of all ordered within-domain jets through order two.
The diagonal argument above handles the countably many members. -/
theorem bnc05_local_c2_compactness {D : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hv : Convex ℝ D) (hU : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {C : ℝ} (hC : 0 ≤ C)
    {Ωn rn φn : ℕ → ℝ × ℝ → ℝ}
    (hΩ : ∀ n, ContDiffOn ℝ 3 (Ωn n) D)
    (hr : ∀ n, ContDiffOn ℝ 3 (rn n) D)
    (hφ : ∀ n, ContDiffOn ℝ 3 (φn n) D)
    (hbΩ : ∀ n, GtCt14.JetDist 3 D (Ωn n) (fun _ => 0) C)
    (hbr : ∀ n, GtCt14.JetDist 3 D (rn n) (fun _ => 0) C)
    (hbφ : ∀ n, GtCt14.JetDist 3 D (φn n) (fun _ => 0) C) :
    ∃ (σ : ℕ → ℕ) (Ω r φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      ContDiffOn ℝ 2 Ω D ∧ ContDiffOn ℝ 2 r D ∧ ContDiffOn ℝ 2 φ D ∧
      GtCt14.UniformJetLimit 2 D (fun n => Ωn (σ n)) Ω ∧
      GtCt14.UniformJetLimit 2 D (fun n => rn (σ n)) r ∧
      GtCt14.UniformJetLimit 2 D (fun n => φn (σ n)) φ := by
  obtain ⟨α,Ω,hα,hΩ',hlΩ⟩ := Loc4Thm171.loc4Thm_compactJets hc hv hU hcl hC
    2 Ωn hΩ hbΩ
  obtain ⟨β,r,hβ,hr',hlr⟩ := Loc4Thm171.loc4Thm_compactJets hc hv hU hcl hC
    2 (fun n => rn (α n)) (fun n => hr (α n)) (fun n => hbr (α n))
  obtain ⟨γ,φ,hγ,hφ',hlφ⟩ := Loc4Thm171.loc4Thm_compactJets hc hv hU hcl hC
    2 (fun n => φn (α (β n))) (fun n => hφ (α (β n))) (fun n => hbφ (α (β n)))
  exact ⟨fun n => α (β (γ n)),Ω,r,φ,hα.comp (hβ.comp hγ),hΩ',hr',hφ',
    Loc4Thm171.uniformJetLimit_subseq hγ (Loc4Thm171.uniformJetLimit_subseq hβ hlΩ),
    Loc4Thm171.uniformJetLimit_subseq hγ hlr,hlφ⟩

end CriticalCollapse.BnChainD
