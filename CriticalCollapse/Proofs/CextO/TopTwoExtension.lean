module

public import CriticalCollapse.Proofs.CextO.PartialExtension
public import CriticalCollapse.Proofs.CextO.TopTwo

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology DoubleNull

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): symmetry of second
within-domain partials supplies all ordered components from the source's three
multi-index components, including points on the carrier boundary. -/
theorem uniformPartialTree_two {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hU : UniqueDiffOn ℝ D) (hacc : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D)
    (hu : ∀ i : Fin 3, UniformContinuousOn (secondPartials D f i) D) :
    UniformPartialTree 2 D f := by
  have hUU : UniformContinuousOn (partialU D (partialU D f)) D := hu 0
  have hUV : UniformContinuousOn (partialU D (partialV D f)) D := hu 1
  have hVV : UniformContinuousOn (partialV D (partialV D f)) D := hu 2
  have hVU : UniformContinuousOn (partialV D (partialU D f)) D :=
    hUV.congr (fun p hp => partialU_partialV_comm hf hU hp (hacc hp))
  exact ⟨⟨hUU, hVU⟩, ⟨hUV, hVV⟩⟩

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): the four source
third-partial multi-indices control all ordered third partials by two within-domain
commutations, so they provide the complete top partial tree of the radius. -/
theorem uniformPartialTree_three {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hU : UniqueDiffOn ℝ D) (hacc : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 3 f D)
    (hu : ∀ i : Fin 4, UniformContinuousOn (thirdPartials D f i) D) :
    UniformPartialTree 3 D f := by
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have he : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
    fun p hp => (partialU_partialV_comm hf2 hU hp (hacc hp)).symm
  have hPU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hU
  have hPV : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hU
  apply And.intro
  · apply uniformPartialTree_two hU hacc hPU
    intro i
    fin_cases i
    · exact hu 0
    · exact (hu 1).congr (fun p hp => (partialU_congr he hp).symm)
    · apply (hu 2).congr
      intro p hp
      change partialU D (partialV D (partialV D f)) p =
        partialV D (partialV D (partialU D f)) p
      rw [partialV_congr he hp]
      exact partialU_partialV_comm hPV hU hp (hacc hp)
  · apply uniformPartialTree_two hU hacc hPV
    intro i
    fin_cases i
    · exact hu 1
    · exact hu 2
    · exact hu 3

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): uniformly continuous source top components
on a compact convex punctured carrier extends omega and phi in C2 and r in C3,
with the source's within-domain derivatives at the missing boundary point. -/
theorem extensions_of_uniformPartialComponents
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ω r φ : ℝ × ℝ → ℝ}
    (hcpt : IsCompact T) (hconv : Convex ℝ T) (hconvD : Convex ℝ (T \ {o}))
    (hcl : closure (interior T) = T) (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (hω : ContDiffOn ℝ 2 ω (T \ {o})) (hr : ContDiffOn ℝ 3 r (T \ {o}))
    (hφ : ContDiffOn ℝ 2 φ (T \ {o}))
    (huφ : ∀ i : Fin 3, UniformContinuousOn (secondPartials (T \ {o}) φ i) (T \ {o}))
    (huω : ∀ i : Fin 3, UniformContinuousOn (secondPartials (T \ {o}) ω i) (T \ {o}))
    (hur : ∀ i : Fin 4, UniformContinuousOn (thirdPartials (T \ {o}) r i) (T \ {o})) :
    ∃ ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn ω' ω (T \ {o}) ∧ EqOn r' r (T \ {o}) ∧ EqOn φ' φ (T \ {o}) ∧
      ContDiffOn ℝ 2 ω' T ∧ ContDiffOn ℝ 3 r' T ∧ ContDiffOn ℝ 2 φ' T := by
  have hID : interior T ⊆ T \ {o} := fun p hp =>
    ⟨interior_subset hp, fun he => hoI (he ▸ hp)⟩
  have hacc : T \ {o} ⊆ closure (interior (T \ {o})) := by
    intro p hp
    have he : interior T ⊆ interior (T \ {o}) := interior_maximal hID isOpen_interior
    exact closure_mono he (hcl.symm ▸ hp.1)
  obtain ⟨ω', eω, hω'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    2 hω (uniformPartialTree_two hUD hacc hω huω)
  obtain ⟨r', er, hr'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    3 hr (uniformPartialTree_three hUD hacc hr hur)
  obtain ⟨φ', eφ, hφ'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    2 hφ (uniformPartialTree_two hUD hacc hφ huφ)
  exact ⟨ω', r', φ', eω, er, eφ, hω', hr', hφ'⟩


/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): finite source topTwo
on a compact convex punctured carrier extends omega and phi in C2 and r in C3,
with the source's within-domain derivatives at the missing boundary point. -/
theorem extensions_of_topTwo
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (hcpt : IsCompact T) (hconv : Convex ℝ T) (hconvD : Convex ℝ (T \ {o}))
    (hcl : closure (interior T) = T) (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (hω : ContDiffOn ℝ 2 ω (T \ {o})) (hr : ContDiffOn ℝ 3 r (T \ {o}))
    (hφ : ContDiffOn ℝ 2 φ (T \ {o})) (hα : 1 / 2 < α)
    (htop : topTwo α (T \ {o}) ω r φ < ⊤) :
    ∃ ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn ω' ω (T \ {o}) ∧ EqOn r' r (T \ {o}) ∧ EqOn φ' φ (T \ {o}) ∧
      ContDiffOn ℝ 2 ω' T ∧ ContDiffOn ℝ 3 r' T ∧ ContDiffOn ℝ 2 φ' T := by
  have hID : interior T ⊆ T \ {o} := fun p hp =>
    ⟨interior_subset hp, fun he => hoI (he ▸ hp)⟩
  have hacc : T \ {o} ⊆ closure (interior (T \ {o})) := by
    intro p hp
    have he : interior T ⊆ interior (T \ {o}) := interior_maximal hID isOpen_interior
    exact closure_mono he (hcl.symm ▸ hp.1)
  obtain ⟨huφ, huω, hur⟩ := topTwo_uniformContinuous_components hα htop
  obtain ⟨ω', eω, hω'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    2 hω (uniformPartialTree_two hUD hacc hω huω)
  obtain ⟨r', er, hr'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    3 hr (uniformPartialTree_three hUD hacc hr hur)
  obtain ⟨φ', eφ, hφ'⟩ := exists_contDiffOn_extension_of_partialTree hcpt hconv hconvD hcl hoT hoI hUD hUT
    2 hφ (uniformPartialTree_two hUD hacc hφ huφ)
  exact ⟨ω', r', φ', eω, er, eφ, hω', hr', hφ'⟩

end CriticalCollapse.CextO
