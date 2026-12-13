module

public import CriticalCollapse.Proofs.NonColl.FullWidth

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(L.2381–2382): every available mixed within-domain jet of an actual
classical solution has the same corner limit along the cone and centre.
Only the source one-sided intervals are used, including their endpoints. -/
theorem nonCollapsingData_cornerJetLimits
    {D : Set (ℝ × ℝ)} {uIn uEps b : ℝ} {k i j : ℕ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ k f D) (hij : i+j ≤ k)
    (hu : uIn ≤ uEps) (hb : uEps ≤ b)
    (hcentre : ∀ u ∈ Icc uIn uEps, (u,u) ∈ D)
    (hcone : ∀ v ∈ Icc uEps b, (uEps,v) ∈ D) :
    Tendsto (fun v => ((partialU D)^[i] ((partialV D)^[j] f)) (uEps,v))
      (𝓝[Icc uEps b] uEps)
      (𝓝 (((partialU D)^[i] ((partialV D)^[j] f)) (uEps,uEps))) ∧
    Tendsto (fun u => ((partialU D)^[i] ((partialV D)^[j] f)) (u,u))
      (𝓝[Icc uIn uEps] uEps)
      (𝓝 (((partialU D)^[i] ((partialV D)^[j] f)) (uEps,uEps))) := by
  have hreg : ContDiffOn ℝ (i+j : ℕ) f D := hf.of_le (by exact_mod_cast hij)
  have hV := Calc.contDiffOn_iterate_partialV hD j i hreg
  have hUV := GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa only [Nat.zero_add] using hV)
  have hcont := hUV.continuousOn
  constructor
  · exact (hcont.comp (continuousOn_const.prodMk continuousOn_id) hcone)
      uEps (left_mem_Icc.mpr hb)
  · exact (hcont.comp (continuousOn_id.prodMk continuousOn_id) hcentre)
      uEps (right_mem_Icc.mpr hu)

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(L.2380–2382), actual-solution conclusion: all scalar and lapse
mixed jets through total order three and all radius mixed jets through
order four have matching cone/centre corner limits. This is a consequence
for the constructed C3 solution; existence for the prescribed data remains
an independent obligation, and C4 compatibility is not asserted. -/
theorem nonCollapsingDataDefinition_actualCornerLimits
    {D : Set (ℝ × ℝ)} {Λ uIn uEps b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hu : uIn ≤ uEps) (hb : uEps ≤ b)
    (hcentre : ∀ u ∈ Icc uIn uEps, (u,u) ∈ D)
    (hcone : ∀ v ∈ Icc uEps b, (uEps,v) ∈ D) :
    (∀ i j, i+j ≤ 3 →
      Tendsto (fun v => ((partialU D)^[i] ((partialV D)^[j] φ)) (uEps,v))
        (𝓝[Icc uEps b] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] φ)) (uEps,uEps))) ∧
      Tendsto (fun u => ((partialU D)^[i] ((partialV D)^[j] φ)) (u,u))
        (𝓝[Icc uIn uEps] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] φ)) (uEps,uEps)))) ∧
    (∀ i j, i+j ≤ 3 →
      Tendsto (fun v => ((partialU D)^[i] ((partialV D)^[j] (fun q => Real.sqrt (Ω q)))) (uEps,v))
        (𝓝[Icc uEps b] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] (fun q => Real.sqrt (Ω q)))) (uEps,uEps))) ∧
      Tendsto (fun u => ((partialU D)^[i] ((partialV D)^[j] (fun q => Real.sqrt (Ω q)))) (u,u))
        (𝓝[Icc uIn uEps] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] (fun q => Real.sqrt (Ω q)))) (uEps,uEps)))) ∧
    (∀ i j, i+j ≤ 4 →
      Tendsto (fun v => ((partialU D)^[i] ((partialV D)^[j] r)) (uEps,v))
        (𝓝[Icc uEps b] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] r)) (uEps,uEps))) ∧
      Tendsto (fun u => ((partialU D)^[i] ((partialV D)^[j] r)) (u,u))
        (𝓝[Icc uIn uEps] uEps)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] r)) (uEps,uEps)))) := by
  exact ⟨fun _ _ hij => nonCollapsingData_cornerJetLimits hs.2.1 hs.2.2.2.2.1
      hij hu hb hcentre hcone,
    fun _ _ hij => nonCollapsingData_cornerJetLimits hs.2.1 (hs.2.2.1.sqrt (fun p hp => (hs.2.2.2.2.2.1 p hp).ne'))
      hij hu hb hcentre hcone,
    fun _ _ hij => nonCollapsingData_cornerJetLimits hs.2.1 hs.2.2.2.1
      hij hu hb hcentre hcone⟩

end CriticalCollapse.NonColl
