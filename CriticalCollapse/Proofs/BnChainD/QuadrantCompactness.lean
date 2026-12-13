module

public import CriticalCollapse.Proofs.BnChainD.Compactness
public import CriticalCollapse.Proofs.AxcGeo2.Carriers
public import CriticalCollapse.Proofs.GGGou2.LowOrders

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 AxcK3Verified Loc4Thm171

/-- Graph node BNC09-06: the source C2
scalar/log-lapse bounds and C3 radius bounds on the translated
quadrant yield one subsequence of actual C1 scalar/log-lapse and C2
radius limits, with uniform convergence of all corresponding
within-quadrant jets. No C2 scalar limit is assumed at this stage. -/
theorem bnc0906_quadrant_compactness {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (quadrant η))
    (hωn : ∀ n, ContDiffOn ℝ 2 (ωn n) (quadrant η))
    (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) (quadrant η))
    (hbr : ∀ n, JetDist 3 (quadrant η) (rn n) (fun _ => 0) C)
    (hbω : ∀ n, JetDist 2 (quadrant η) (ωn n) (fun _ => 0) C)
    (hbφ : ∀ n, JetDist 2 (quadrant η) (φn n) (fun _ => 0) C) :
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      ContDiffOn ℝ 2 r (quadrant η) ∧
      ContDiffOn ℝ 1 ω (quadrant η) ∧ ContDiffOn ℝ 1 φ (quadrant η) ∧
      UniformJetLimit 2 (quadrant η) (fun n => rn (σ n)) r ∧
      UniformJetLimit 1 (quadrant η) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 1 (quadrant η) (fun n => φn (σ n)) φ := by
  have hK : IsCompact (quadrant η) := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ (quadrant η) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hu : UniqueDiffOn ℝ (quadrant η) := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  have hi : (interior (quadrant η)).Nonempty := by
    simpa only [quadrant,uIcc_of_le hη.le] using
      GGGou2.rectangle_interior_nonempty hη.ne hη.ne
  have hcl : quadrant η ⊆ closure (interior (quadrant η)) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  obtain ⟨α,r,hα,hr,lr⟩ := loc4Thm_compactJets hK hv hu hcl hC 2 rn hrn hbr
  obtain ⟨β,ω,hβ,hω,lω⟩ := loc4Thm_compactJets hK hv hu hcl hC 1
    (fun n => ωn (α n)) (fun n => hωn (α n)) (fun n => hbω (α n))
  obtain ⟨γ,φ,hγ,hφ,lφ⟩ := loc4Thm_compactJets hK hv hu hcl hC 1
    (fun n => φn (α (β n))) (fun n => hφn (α (β n))) (fun n => hbφ (α (β n)))
  exact ⟨fun n => α (β (γ n)),r,ω,φ,hα.comp (hβ.comp hγ),hr,hω,hφ,
    uniformJetLimit_subseq hγ (uniformJetLimit_subseq hβ lr),
    uniformJetLimit_subseq hγ lω,lφ⟩

end CriticalCollapse.BnChainD
