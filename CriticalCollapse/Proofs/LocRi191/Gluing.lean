module

public import CriticalCollapse.Proofs.CextO.Locality

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Filter Topology

/-- Graph nodes GT-CONT-U and GT-23#stepping-bootstrap
: local gluing:
classical regularity and the five frozen equations transfer from source
solutions whose domain and field germs cover the target domain. -/
theorem doubleNullSolution_of_local_models {k : ℕ} {Λ : ℝ}
    {E : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hk : 2 ≤ k) (hE : UniqueDiffOn ℝ E)
    (hloc : ∀ p ∈ E, ∃ (S : Set (ℝ × ℝ)) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      p ∈ S ∧ IsDoubleNullSolution k Λ S Ω₀ r₀ φ₀ ∧ S =ᶠ[𝓝 p] E ∧
      EqOn Ω Ω₀ S ∧ EqOn r r₀ S ∧ EqOn φ φ₀ S) :
    IsDoubleNullSolution k Λ E Ω r φ := by
  apply Model2.pDoubleNullSystem_iff.mpr
  refine ⟨hk,hE,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨S,Ω₀,r₀,φ₀,hpS,hs,hg,hΩ,hr,hφ⟩ := hloc p hp
    exact ((hs.2.2.1 p hpS).congr_of_mem hΩ hpS).congr_set hg
  · intro p hp
    obtain ⟨S,Ω₀,r₀,φ₀,hpS,hs,hg,hΩ,hr,hφ⟩ := hloc p hp
    exact ((hs.2.2.2.1 p hpS).congr_of_mem hr hpS).congr_set hg
  · intro p hp
    obtain ⟨S,Ω₀,r₀,φ₀,hpS,hs,hg,hΩ,hr,hφ⟩ := hloc p hp
    exact ((hs.2.2.2.2.1 p hpS).congr_of_mem hφ hpS).congr_set hg
  · intro p hp
    obtain ⟨S,Ω₀,r₀,φ₀,hpS,hs,hg,hΩ,hr,hφ⟩ := hloc p hp
    exact (hΩ hpS) ▸ hs.2.2.2.2.2.1 p hpS
  · intro p hp
    obtain ⟨S,Ω₀,r₀,φ₀,hpS,hs,hg,hΩ,hr,hφ⟩ := hloc p hp
    have hΩg : Ω₀ =ᶠ[𝓝[S] p] Ω :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (hΩ hq).symm)
    have hrg : r₀ =ᶠ[𝓝[S] p] r :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (hr hq).symm)
    have hφg : φ₀ =ᶠ[𝓝[S] p] φ :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (hφ hq).symm)
    exact CextO.doubleNullSystemAt_germ hg hΩg hrg hφg (hΩ hpS).symm (hr hpS).symm
      (hφ hpS).symm ((Model2.pDoubleNullSystem_iff.mp hs).2.2.2.2.2.2 p hpS)

end CriticalCollapse.LocRi191
