module

public import CriticalCollapse.Proofs.B0x287.Gauge
public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0x287

/-- Graph node B0-MAX, analytic step:
a continuous extension across the centre endpoint contradicts centre blowup.
The domain is the source model triangle cut off at `u = vStar`. -/
theorem b0Max_centreContradiction {k : ℕ} {Λ rIn vStar : ℝ}
    {φ0 : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hvStar : 0 < vStar)
    (hBlowup : Tendsto (fun s => φ (s,s)) (𝓝[<] vStar) atTop)
    {D' : Set (ℝ × ℝ)} {Ω' r' φ' : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φ0 D' Ω' r' φ')
    (hsub : gaugeD rIn vStar ⊆ D')
    (hφ : EqOn φ φ' (gaugeD rIn vStar)) : D' = gaugeD rIn vStar := by
  apply Subset.antisymm _ hsub
  intro p hp
  have hpT := hdev.2.1 hp
  refine ⟨hpT, ?_⟩
  by_contra hlt
  have hvp : vStar ≤ p.1 := le_of_not_gt hlt
  have hvT : (vStar,vStar) ∈ domainOfDependence rIn :=
    ⟨hvStar.le, le_rfl, hvp.trans (hpT.2.1.trans hpT.2.2)⟩
  have hvD : (vStar,vStar) ∈ D' :=
    hdev.2.2.2.1 p hp _ hvT hvp (hvp.trans hpT.2.1)
  have hdiag : Tendsto (fun s : ℝ => (s,s)) (𝓝[<] vStar)
      (𝓝[D'] (vStar,vStar)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hvStar] with s hs
    apply hsub
    exact ⟨⟨hs.1.le, le_rfl, hs.2.le.trans hvT.2.2⟩, hs.2⟩
  have hfinite : Tendsto (fun s => φ' (s,s)) (𝓝[<] vStar)
      (𝓝 (φ' (vStar,vStar))) :=
    (hdev.2.2.2.2.2.1.2.2.2.2.1.continuousOn _ hvD).tendsto.comp hdiag
  have hinfty : Tendsto (fun s => φ' (s,s)) (𝓝[<] vStar) atTop := by
    apply hBlowup.congr'
    filter_upwards [Ioo_mem_nhdsLT hvStar] with s hs
    exact hφ ⟨⟨hs.1.le, le_rfl, hs.2.le.trans hvT.2.2⟩, hs.2⟩
  exact not_tendsto_nhds_of_tendsto_atTop hinfty _ hfinite

/-- Graph node B0-ALLMAX: the full development
and no-extension conclusions imply equality of every maximal development,
including equality of all three fields on their domain. GT-21 and GT-19 are
landed results; fields outside a development domain are not compared. -/
theorem b0Allmax_of_inputs {Λ rIn : ℝ} {φ0 : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hB0DEV : IsDevelopment 3 Λ rIn φ0 D Ω r φ)
    (hB0MAX : ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn φ0 D' Ω' r' φ' → D ⊆ D' →
      EqOn Ω Ω' D → EqOn r r' D → EqOn φ φ' D → D' = D) :
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ0 D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
  have hmax : IsMaximalDevelopment 3 Λ rIn φ0 D Ω r φ := ⟨hB0DEV, hB0MAX⟩
  obtain ⟨_, ⟨_, huniq⟩, _⟩ := Gt21Fix188.gt21 ⟨D, Ω, r, φ, hB0DEV⟩
  intro D' Ω' r' φ' h'
  have hD := (huniq D' Ω' r' φ' h').1.trans (huniq D Ω r φ hmax).1.symm
  have heq := GtCore148.gt19_sameData h'.1 hB0DEV
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro p hp
    exact congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) (heq ⟨hD.symm ▸ hp, hp⟩)
  · intro p hp
    exact congrArg Prod.fst (heq ⟨hD.symm ▸ hp, hp⟩)
  · intro p hp
    exact congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) (heq ⟨hD.symm ▸ hp, hp⟩)

end CriticalCollapse.B0ChainB
