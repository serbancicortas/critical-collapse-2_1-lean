module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainD.EqualRadius

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14

/-- Graph node BNC-05#compactness:
all seven actual ordered jets agree under restriction to a full-dimensional
uniquely differentiable compact set. No Euclidean-interior assumption
is made at a point of the retained centre or initial edge. -/
theorem bnc05_jet_subset {S T : Set (ℝ × ℝ)} (hST : S ⊆ T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
    EqOn (bnc05Jet S f) (bnc05Jet T f) S := by
  have eU {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g T) :
      EqOn (partialU S g) (partialU T g) S := fun p hp =>
    Model2.partialU_subset hST hS hp (hg.differentiableOn (by norm_num) p (hST hp))
  have eV {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g T) :
      EqOn (partialV S g) (partialV T g) S := fun p hp =>
    Model2.partialV_subset hST hS hp (hg.differentiableOn (by norm_num) p (hST hp))
  have eu := eU (hf.of_le (by norm_num))
  have ev := eV (hf.of_le (by norm_num))
  intro p hp
  funext j
  fin_cases j
  · rfl
  · exact eu hp
  · exact ev hp
  · exact (Calc.partialU_congr eu hp).trans (eU (Calc.contDiffOn_partialU hT hf) hp)
  · exact (Calc.partialV_congr eu hp).trans (eV (Calc.contDiffOn_partialU hT hf) hp)
  · exact (Calc.partialU_congr ev hp).trans (eU (Calc.contDiffOn_partialV hT hf) hp)
  · exact (Calc.partialV_congr ev hp).trans (eV (Calc.contDiffOn_partialV hT hf) hp)

/-- Graph node BNC-05#compactness:
uniform convergence of the finite jet vector implies uniform convergence
of each scalar coordinate in that SAME vector. -/
theorem bnc05_jet_coordinate_limit {S : Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → Fin 7 → ℝ} {q : ℝ × ℝ → Fin 7 → ℝ}
    (hF : TendstoUniformlyOn F q atTop S) (j : Fin 7) :
    TendstoUniformlyOn (fun n p => F n p j) (fun p => q p j) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro δ hδ
  filter_upwards [hF δ hδ] with n hn p hp
  have hh := norm_le_pi_norm (q p-F n p) j
  simpa only [Real.dist_eq,dist_eq_norm,Pi.sub_apply,Real.norm_eq_abs] using
    hh.trans_lt (hn p hp)

/-- Graph node BNC-05#compactness:
a finite jet-vector limit on a compact convex carrier reconstructs an
ACTUAL classical C2 function; its seven derivatives equal the vector.
No differentiability or compatibility of the putative limit is assumed. -/
theorem bnc05_reconstruct_compact_jet {S : Set (ℝ × ℝ)}
    (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) (hacc : S ⊆ closure (interior S))
    {f : ℕ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → Fin 7 → ℝ}
    (hf : ∀ n, ContDiffOn ℝ 2 (f n) S)
    (hl : TendstoUniformlyOn (fun n p => bnc05Jet S (f n) p) q atTop S) :
    ContDiffOn ℝ 2 (fun p => q p 0) S ∧
      UniformJetLimit 2 S f (fun p => q p 0) ∧
      EqOn (bnc05Jet S (fun p => q p 0)) q S := by
  have hc (j : Fin 7) := bnc05_jet_coordinate_limit hl j
  have hCauchy : UniformJetCauchy 2 S f :=
    ⟨(hc 0).uniformCauchySeqOn,
      ⟨(hc 1).uniformCauchySeqOn,(hc 3).uniformCauchySeqOn,(hc 4).uniformCauchySeqOn⟩,
      ⟨(hc 2).uniformCauchySeqOn,(hc 5).uniformCauchySeqOn,(hc 6).uniformCauchySeqOn⟩⟩
  obtain ⟨g,hg,hgl⟩ := exists_contDiffOn_uniformJetLimit hS hU hacc 2 f hf hCauchy
  have he : EqOn g (fun p => q p 0) S := by
    intro p hp
    exact tendsto_nhds_unique (hgl.tendsto.tendsto_at hp) ((hc 0).tendsto_at hp)
  have hq : ContDiffOn ℝ 2 (fun p => q p 0) S := hg.congr he.symm
  have hlq : UniformJetLimit 2 S f (fun p => q p 0) := hgl.congr he
  refine ⟨hq,hlq,?_⟩
  intro p hp
  funext j
  fin_cases j
  · exact tendsto_nhds_unique (hlq.1.tendsto_at hp) ((hc 0).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.1.1.tendsto_at hp) ((hc 1).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.2.1.tendsto_at hp) ((hc 2).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.1.2.1.tendsto_at hp) ((hc 3).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.1.2.2.tendsto_at hp) ((hc 4).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.2.2.1.tendsto_at hp) ((hc 5).tendsto_at hp)
  · exact tendsto_nhds_unique (hlq.2.2.2.2.tendsto_at hp) ((hc 6).tendsto_at hp)

end CriticalCollapse.BnChainD
