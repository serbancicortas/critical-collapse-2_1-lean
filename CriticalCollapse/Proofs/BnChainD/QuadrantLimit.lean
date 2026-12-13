module

public import CriticalCollapse.Proofs.BnChainD.QuadrantCompactness
public import CriticalCollapse.Proofs.BnChainD.IntegralSystemLimit

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 AxcK3Verified AxcGeo2

/-- Graph node BNC09-06: construct one
actual quadrant limit and pass the complete integral system on that
witness. The C1 size and linear radius lower bound survive with
their original constants, as required for uniform-size uniqueness. -/
theorem bnc0906_quadrant_integral_compactness {η Λ c C : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hC : 0 ≤ C)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (quadrant η))
    (hωn : ∀ n, ContDiffOn ℝ 2 (ωn n) (quadrant η))
    (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) (quadrant η))
    (hbr : ∀ n, JetDist 3 (quadrant η) (rn n) (fun _ => 0) C)
    (hbω : ∀ n, JetDist 2 (quadrant η) (ωn n) (fun _ => 0) C)
    (hbφ : ∀ n, JetDist 2 (quadrant η) (φn n) (fun _ => 0) C)
    (hIF : ∀ n, IsIFSolution η Λ (rn n) (ωn n) (φn n))
    (hlinear : ∀ n, ∀ z ∈ quadrant η, c*(z.1+z.2) ≤ rn n z) :
    ∃ (σ : ℕ → ℕ) (r ω φ : ℝ × ℝ → ℝ), StrictMono σ ∧
      ContDiffOn ℝ 2 r (quadrant η) ∧
      ContDiffOn ℝ 1 ω (quadrant η) ∧ ContDiffOn ℝ 1 φ (quadrant η) ∧
      UniformJetLimit 2 (quadrant η) (fun n => rn (σ n)) r ∧
      UniformJetLimit 1 (quadrant η) (fun n => ωn (σ n)) ω ∧
      UniformJetLimit 1 (quadrant η) (fun n => φn (σ n)) φ ∧
      IsIFSolution η Λ r ω φ ∧
      JetDist 1 (quadrant η) r (fun _ => 0) C ∧
      JetDist 1 (quadrant η) ω (fun _ => 0) C ∧
      JetDist 1 (quadrant η) φ (fun _ => 0) C ∧
      ∀ z ∈ quadrant η, c*(z.1+z.2) ≤ r z := by
  obtain ⟨σ,r,ω,φ,hσ,hr,hω,hφ,lr,lω,lφ⟩ :=
    bnc0906_quadrant_compactness hη hC hrn hωn hφn hbr hbω hbφ
  have lr1 := Loc4Thm171.uniformJetLimit_mono (by norm_num : 1 ≤ 2) lr
  have br : JetDist 1 (quadrant η) r (fun _ => 0) C :=
    (JetDist.of_limit lr1 (Eventually.of_forall (fun n => (hbr (σ n)).lower.lower.symm))).symm
  have bω : JetDist 1 (quadrant η) ω (fun _ => 0) C :=
    (JetDist.of_limit lω (Eventually.of_forall (fun n => (hbω (σ n)).lower.symm))).symm
  have bφ : JetDist 1 (quadrant η) φ (fun _ => 0) C :=
    (JetDist.of_limit lφ (Eventually.of_forall (fun n => (hbφ (σ n)).lower.symm))).symm
  refine ⟨σ,r,ω,φ,hσ,hr,hω,hφ,lr,lω,lφ,?_,br,bω,bφ,?_⟩
  · exact bnc0906_integral_system_limit hη hc hC
      (fun n => (hrn (σ n)).of_le (by norm_num))
      (fun n => (hωn (σ n)).of_le (by norm_num))
      (fun n => (hφn (σ n)).of_le (by norm_num))
      (hr.of_le (by norm_num)) hω hφ (fun n => hIF (σ n))
      (fun n => hlinear (σ n)) (fun n => (hbr (σ n)).lower.lower)
      (fun n => (hbφ (σ n)).lower) lr1 lω lφ
  · intro z hz
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (lr.1.tendsto_at hz)
      (Eventually.of_forall (fun n => hlinear (σ n) z hz))

end CriticalCollapse.BnChainD
