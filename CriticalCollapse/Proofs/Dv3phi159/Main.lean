module

public import CriticalCollapse.Proofs.SmallA150.Dv3phi
public import CriticalCollapse.Proofs.Dv3phi159.Frechet

@[expose] public section
namespace CriticalCollapse.Dv3phi159
open Set Filter Topology

/-- Graph node MG-W3V#dv3phi (Steps 3-4; pointwise at every
`(u₁,v₁) ∈ D \ Γ`, as the node's quantifier states). Let `D` be a development (`k ≥ 2`) of
`φ_d ∈ C³([0,R])`, `p = (u₁,v₁) ∈ D \ Γ`, `Z := ∂_v²φ`, `N := ∂_u∂_vφ`, `a := -∂_u r/(2r)`,
`S` as in L1067 (`Ode.mgW3vA`, `Ode.mgW3vS`). Then, with all partials within `D`:
(1) `Z` is differentiable within `D` at `p` (so `∂_v Z = ∂_v³φ` exists there) and `∂_v Z`
is continuous at `p` within `D`;
(2) `∂_u Z = a Z + S = ∂_v N` at `p`;
(3) (T3): the `u`-slice derivative of `∂_v³φ` at `p`, within the `v₁`-slice of `D`, equals
`a ∂_v³φ + ∂_v a ∂_v²φ + ∂_v S`. -/
theorem mgW3vDv3phi {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {p : ℝ × ℝ} (hp : p ∈ D) (hpc : p ∉ centerLine) :
    DifferentiableWithinAt ℝ (partialV D (partialV D φ)) D p ∧
    ContinuousWithinAt (partialV D (partialV D (partialV D φ))) D p ∧
    (partialU D (partialV D (partialV D φ)) p =
        Ode.mgW3vA D r p * partialV D (partialV D φ) p + Ode.mgW3vS D r φ p ∧
      partialV D (partialU D (partialV D φ)) p =
        Ode.mgW3vA D r p * partialV D (partialV D φ) p + Ode.mgW3vS D r φ p) ∧
    HasDerivWithinAt (fun s => partialV D (partialV D (partialV D φ)) (s, p.2))
      (Ode.mgW3vA D r p * partialV D (partialV D (partialV D φ)) p +
        partialV D (Ode.mgW3vA D r) p * partialV D (partialV D φ) p +
        partialV D (Ode.mgW3vS D r φ) p)
      {s | (s, p.2) ∈ D} p.1 := by
  obtain ⟨U, l, h, hU, hUl, hlh, hK, hpK, hKn⟩ := SmallA150.mgW3vStep0Box hd hp hpc
  obtain ⟨W, hWc, hWv, hWu, hT3⟩ := SmallA150.mgW3vDv3phi hd hf hU hlh hUl hK
  set K := Icc 0 U ×ˢ Icc l h with hKdef
  set Z := partialV D (partialV D φ) with hZdef
  have hUD : ∀ q ∈ K, UniqueDiffWithinAt ℝ D q := fun q hq =>
    ((uniqueDiffOn_Icc hU |>.prod (uniqueDiffOn_Icc hlh)) q hq).mono_nhds
      (nhdsWithin_mono q hK)
  -- Fréchet differentiability within K at every point of K
  have hF : ∀ q ∈ K, HasFDerivWithinAt Z
      ((Ode.mgW3vA D r q * Z q + Ode.mgW3vS D r φ q) • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        W q • (ContinuousLinearMap.snd ℝ ℝ ℝ)) K q := fun q hq =>
    hasFDerivWithinAt_box hWc hWv (by exact (hWu q.1 hq.1 q.2 hq.2).1) hq
  have hFD : ∀ q ∈ K, K ∈ 𝓝[D] q → HasFDerivWithinAt Z
      ((Ode.mgW3vA D r q * Z q + Ode.mgW3vS D r φ q) • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        W q • (ContinuousLinearMap.snd ℝ ℝ ℝ)) D q := fun q hq hn =>
    (hF q hq).mono_of_mem_nhdsWithin hn
  have hVp : ∀ q ∈ K, K ∈ 𝓝[D] q → partialV D Z q = W q ∧
      partialU D Z q = Ode.mgW3vA D r q * Z q + Ode.mgW3vS D r φ q := by
    intro q hq hn
    have := (hFD q hq hn).fderivWithin (hUD q hq)
    constructor
    · simp [partialV, this]
    · simp [partialU, this]
  have hev : ∀ᶠ q in 𝓝[D] p, q ∈ K ∧ K ∈ 𝓝[D] q := by
    have h1 : ∀ᶠ q in 𝓝[D] p, q ∈ K := hKn
    exact h1.and (eventually_eventually_nhdsWithin.2 h1)
  have hpp := hVp p hpK hKn
  refine ⟨(hFD p hpK hKn).differentiableWithinAt, ?_, ⟨hpp.2, ?_⟩, ?_⟩
  · have hc : ContinuousWithinAt W D p := (hWc p hpK).mono_of_mem_nhdsWithin hKn
    refine hc.congr_of_eventuallyEq ?_ hpp.1
    filter_upwards [hev] with q hq using (hVp q hq.1 hq.2).1
  · exact ((hWu p.1 hpK.1 p.2 hpK.2).2)
  · -- (T3) pulled back to the `u`-slice of `D` through `p`
    have hmap : Tendsto (fun s : ℝ => (s, p.2)) (𝓝[{s | (s, p.2) ∈ D}] p.1) (𝓝[D] p) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin
    have hIcc : Icc 0 U ∈ 𝓝[{s | (s, p.2) ∈ D}] p.1 := by
      filter_upwards [hmap.eventually (show ∀ᶠ q in 𝓝[D] p, q ∈ K from hKn)] with s hs
      exact hs.1
    have hb := (hT3 p.1 hpK.1 p.2 hpK.2).mono_of_mem_nhdsWithin hIcc
    have heq : (fun s => partialV D Z (s, p.2)) =ᶠ[𝓝[{s | (s, p.2) ∈ D}] p.1]
        (fun s => W (s, p.2)) := by
      filter_upwards [hmap.eventually hev] with s hs using (hVp _ hs.1 hs.2).1
    have := hb.congr_of_eventuallyEq heq hpp.1
    rw [hpp.1]
    exact this

end CriticalCollapse.Dv3phi159
