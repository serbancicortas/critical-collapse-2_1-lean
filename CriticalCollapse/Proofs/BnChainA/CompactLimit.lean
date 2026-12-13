module

public import CriticalCollapse.Proofs.Loc4Thm171.LimitPass
public import CriticalCollapse.Proofs.BnChainA.PuncturedLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc181 Loc4 Loc4b GtCt14 Abel Loc4Tame157 Loc4Thm171
open _root_.CriticalCollapse.Inv

/-- Graph node BNC09-Rp-LOC#limit-c3, compactness step
: the actual uniform C3/C4 bound yields
one subsequence for all three fields, converging in C2/C3 on the
same closed quadrant. No pre-existing value limit is a premise. -/
theorem bnc09RpLoc_compact_subsequence {c η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 4 (rn n) (bnc09Quadrant c η))
    (hωn : ∀ n, ContDiffOn ℝ 3 (ωn n) (bnc09Quadrant c η))
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bnc09Quadrant c η))
    (hbound : ∀ n,
      fieldCkNorm 3 (bnc09Quadrant c η) (φn n) +
      fieldCkNorm 3 (bnc09Quadrant c η) (ωn n) +
      fieldCkNorm 4 (bnc09Quadrant c η) (rn n) ≤ C) :
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      ContDiffOn ℝ 3 r (bnc09Quadrant c η) ∧
      ContDiffOn ℝ 2 ω (bnc09Quadrant c η) ∧
      ContDiffOn ℝ 2 φ (bnc09Quadrant c η) ∧
      UniformJetLimit 3 (bnc09Quadrant c η) (fun n => rn (σ n)) r ∧
      UniformJetLimit 2 (bnc09Quadrant c η) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 2 (bnc09Quadrant c η) (fun n => φn (σ n)) φ := by
  let Q := bnc09Quadrant c η
  have hcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have huniq : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc (by linarith : c-η<c)).prod
      (uniqueDiffOn_Icc (by linarith : c<c+η))
  have hint : (interior Q).Nonempty := by
    refine ⟨(c-η/2,c+η/2),?_⟩
    change (c-η/2,c+η/2) ∈ interior (Icc (c-η) c ×ˢ Icc c (c+η))
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have br (n : ℕ) : JetDist 4 Q (rn n) (fun _ => 0) C := by
    apply jetDist_of_orderBounds hcomp huniq hC (hrn n)
    intro i hi
    apply (orderNorm_le_ckNorm hcomp huniq (hrn n) hi).trans
    linarith [hbound n,fieldCkNorm_nonneg 3 Q (ωn n),fieldCkNorm_nonneg 3 Q (φn n)]
  have bw (n : ℕ) : JetDist 3 Q (ωn n) (fun _ => 0) C := by
    apply jetDist_of_orderBounds hcomp huniq hC (hωn n)
    intro i hi
    apply (orderNorm_le_ckNorm hcomp huniq (hωn n) hi).trans
    linarith [hbound n,fieldCkNorm_nonneg 4 Q (rn n),fieldCkNorm_nonneg 3 Q (φn n)]
  have bp (n : ℕ) : JetDist 3 Q (φn n) (fun _ => 0) C := by
    apply jetDist_of_orderBounds hcomp huniq hC (hφn n)
    intro i hi
    apply (orderNorm_le_ckNorm hcomp huniq (hφn n) hi).trans
    linarith [hbound n,fieldCkNorm_nonneg 4 Q (rn n),fieldCkNorm_nonneg 3 Q (ωn n)]
  obtain ⟨α,r,hα,hr,hlr⟩ := loc4Thm_compactJets hcomp hconv huniq hcl hC 3 rn hrn br
  obtain ⟨β,ω,hβ,hω,hlω⟩ := loc4Thm_compactJets hcomp hconv huniq hcl hC 2
    (fun n => ωn (α n)) (fun n => hωn (α n)) (fun n => bw (α n))
  obtain ⟨γ,φ,hγ,hφ,hlφ⟩ := loc4Thm_compactJets hcomp hconv huniq hcl hC 2
    (fun n => φn (α (β n))) (fun n => hφn (α (β n))) (fun n => bp (α (β n)))
  exact ⟨fun n => α (β (γ n)),r,ω,φ,hα.comp (hβ.comp hγ),hr,hω,hφ,
    uniformJetLimit_subseq hγ (uniformJetLimit_subseq hβ hlr),
    uniformJetLimit_subseq hγ hlω,hlφ⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, limiting radius geometry
: the source lower bound and corner value
pass to the extracted limit on the entire closed quadrant. -/
theorem bnc09RpLoc_limit_radius_geometry {c η : ℝ}
    {rn : ℕ → ℝ × ℝ → ℝ} {r : ℝ × ℝ → ℝ}
    (hη : 0 ≤ η)
    (hl : TendstoUniformlyOn rn r atTop (bnc09Quadrant c η))
    (hzero : ∀ n, rn n (c,c) = 0)
    (hlow : ∀ n p, p ∈ bnc09Quadrant c η → (p.2-p.1)/4 ≤ rn n p) :
    r (c,c) = 0 ∧ ∀ p ∈ bnc09Quadrant c η, (p.2-p.1)/4 ≤ r p := by
  constructor
  · have hp : (c,c) ∈ bnc09Quadrant c η :=
      ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩
    have hh := hl.tendsto_at hp
    simp only [hzero] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · intro p hp
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hl.tendsto_at hp)
      (Eventually.of_forall (fun n => hlow n p hp))

/-- Graph node BNC09-Rp-LOC#limit-c3, actual edge data
: uniform convergence of the approximants
and their prescribed cone data gives the literal limiting data on
either closed edge. Equality at the common corner is included. -/
theorem bnc09RpLoc_limit_edge_data {D E : Set (ℝ × ℝ)}
    {fn en : ℕ → ℝ × ℝ → ℝ} {f e : ℝ × ℝ → ℝ}
    (hED : E ⊆ D) (hf : TendstoUniformlyOn fn f atTop D)
    (he : TendstoUniformlyOn en e atTop E) (hdata : ∀ n, EqOn (fn n) (en n) E) :
    EqOn f e E := by
  intro p hp
  have hh := hf.tendsto_at (hED hp)
  have hi := he.tendsto_at hp
  have heq : (fun n => fn n p) = fun n => en n p := funext (fun n => hdata n hp)
  rw [heq] at hh
  exact tendsto_nhds_unique hh hi

/-- Graph node BNC09-Rp-LOC#limit-c3, joint radius derivative limit
: the coordinate-jet compactness conclusion gives
the full within-domain derivative convergence used by the kernel limit. -/
theorem bnc09RpLoc_gradient_of_coordinate_limit {D : Set (ℝ × ℝ)}
    {rn : ℕ → ℝ × ℝ → ℝ} {r : ℝ × ℝ → ℝ}
    (hl : UniformJetLimit 1 D rn r) :
    TendstoUniformlyOn (fun n => fderivWithin ℝ (rn n) D)
      (fderivWithin ℝ r D) atTop D := by
  have hh := tendstoUniformlyOn_derivativeFromPartials hl.2.1.tendsto hl.2.2.tendsto
  simpa only [CextO.derivativeFromPartials_eq] using hh

end CriticalCollapse.BnChainA
