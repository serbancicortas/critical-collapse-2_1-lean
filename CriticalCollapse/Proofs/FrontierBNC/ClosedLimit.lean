module

public import CriticalCollapse.Proofs.BnChainD.ExactClosedCompactness
public import CriticalCollapse.Proofs.BnChainE.TopData

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology Bnc181 BnChainD BnChainE GtCt14

/-- Graph node BNC-06.
Extract the closed solution limit using the third-jet and positivity bounds
on the moving polygons. The centre datum and the top trace are inherited
from their prescribed limits. -/
theorem retainedSequence_hasClosedLimit
    {a u X Λ B m : ℝ} (hu : a < u) (hX : u < X)
    (hB : 0 < B) (hm : 0 < m)
    {un Xn : ℕ → ℝ} (hgeom : ∀ k, a < un k ∧ un k < Xn k)
    (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ} {dn : ℕ → ℝ → ℝ} {datum : ℝ → ℝ}
    {top : ℕ → ℝ → Fin 3 → ℝ} {top₀ : ℝ → Fin 3 → ℝ} :
    let D := fun k => bnc04Domain a (un k) (Xn k)
    let S := bnc05OpenPolygon a u X
    let K := bnc04Domain a u X
    (∀ k, IsDoubleNullSolution 3 Λ (D k) (f k 0) (f k 1) (f k 2)) →
    (∀ k j, JetDist 3 (D k) (f k j) (fun _ => 0) B) →
    (∀ k, ∀ p ∈ D k, m ≤ f k 0 p ∧ m ≤ partialV (D k) (f k 1) p) →
    (∀ k, ∀ t ∈ Icc a (un k), f k 1 (t,t)=0 ∧ partialV (D k) (f k 1) (t,t)=1/2 ∧
      f k 0 (t,t)=1 ∧ f k 2 (t,t)=dn k t) →
    (∀ t ∈ Ico a u, Tendsto (fun k => dn k t) atTop (𝓝 (datum t))) →
    ContinuousOn datum (Icc a u) →
    (∀ k j, ∀ ξ ∈ Icc (un k) (Xn k), f k j (un k,ξ)=top k ξ j) →
    (∀ j, ∀ ξ ∈ Ioo u X, Tendsto (fun k => top k ξ j) atTop (𝓝 (top₀ ξ j))) →
    (∀ j, ContinuousOn (fun ξ => top₀ ξ j) (Icc u X)) →
    ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ K (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) K) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ j,
        TendstoUniformlyOn (fun k => bnc05Jet (D (σ k)) (f (σ k) j))
          (bnc05Jet K (g j)) atTop Q) ∧
      (∀ p ∈ K, m ≤ g 0 p ∧ m ≤ partialV K (g 1) p) ∧
      (∀ p ∈ K ∩ centerLine,
        g 1 p=0 ∧ partialV K (g 1) p=1/2 ∧ g 0 p=1 ∧ g 2 p=datum p.1) ∧
      ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ)=top₀ ξ j := by
  intro D S K hsol hbound hlower hcentre hdata hdatum htrace htop htop₀
  have hreg (k : ℕ) (j : Fin 3) : ContDiffOn ℝ 3 (f k j) (D k) := by
    have hs := hsol k
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  obtain ⟨σ,g,hσ,hmodel,hlim,_,hlip,hlower',hcentre'⟩ :=
    bnc05_compact_model_limit hu hX hB.le hm hgeom hlu hlX hreg hbound
      (fun k => GtMisc.gt19_solution_two (hsol k)) hlower hcentre hdata
  have hS := (bnc05_open_polygon_uniqueDiff hu hX).2
  have hK := Cext206.bn17_uniqueDiff hu hX
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (g j) S := by
    fin_cases j
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1.of_le (by norm_num)
    · exact hmodel.2.2.2.2.1
  have huc (j : Fin 3) := bnc05_frechet_jets_lipschitz hS (hg j) (hlip j)
  obtain ⟨G,he,hG,_,hmodelG,hcentreG,hlowΩ,hlowr,_⟩ :=
    bnc05_classK_extension hu hX hm hm hmodel
      (fun j => ⟨(huc j).1,(huc j).2.1⟩) (fun j => (huc j).2.2)
      (fun p hp => (hlower' p hp).1) (fun p hp => (hlower' p hp).2) hdatum hcentre'
  have hSK : S ⊆ K := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hU (k : ℕ) (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ D k) :
      |partialU (D k) (f k j) p| ≤ B := by
    simpa [Loc4b.pd] using ((hbound k j).pd_zero true).zero p hp
  have hv (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun k => f (σ k) j p) atTop (𝓝 (G j p)) := by
    have hvalue := ((continuous_apply (0 : Fin 7)).tendsto _).comp
      ((hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p))
    simpa [bnc05Jet,Function.comp_def,he j hp] using hvalue
  have htr := bnc05_trace_of_ambient_fields hu hX (hlu.comp hσ.tendsto_atTop)
    (hlX.comp hσ.tendsto_atTop) (fun k j => (hreg (σ k) j).of_le (by norm_num))
    (fun j => (hG j).continuousOn) (fun k => hU (σ k)) (fun k => htrace (σ k)) hv
    (fun j x hx => (htop j x hx).comp hσ.tendsto_atTop) htop₀
  refine ⟨σ,G,hσ,hmodelG,hG,?_,fun p hp => ⟨hlowΩ p hp,hlowr p hp⟩,hcentreG,htr.2⟩
  intro Q hQ hQS j
  apply (hlim Q hQ hQS j).congr_right
  intro p hp
  have hp' := hQS hp
  exact (bnc05_jet_congr (he j) hp').symm.trans (bnc05_jet_subset hSK hS hK (hG j) hp')

end CriticalCollapse.FrontierBNC
