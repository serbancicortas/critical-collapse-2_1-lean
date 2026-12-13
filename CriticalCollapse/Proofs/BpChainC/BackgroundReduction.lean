module

public import CriticalCollapse.Proofs.BpChainC.GeneralTransport
public import CriticalCollapse.Proofs.Bpx292.Reduction
public import CriticalCollapse.Proofs.Bpx292.Application

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292

/-- Graph node BP-RED, general-p
background specialization of the landed reduction proof. The proof uses
only agreement of the integral profile below the cutoff and maximal
uniqueness. Every reduction clause is retained; derivatives are within-domain. -/
theorem bpRed_background {pExp : ℕ} {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀ : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar} ∧
      IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hBlowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn (phiLam pExp φ₀ vStar lam) D Ω2 r φ) :
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint rIn D (vStar, vStar) ∧ FormsSingularity rIn D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar)) := by
  have hv := hvStar.1
  have hvr := hvStar.2
  have hbT : (vStar, vStar) ∈ domainOfDependence rIn := ⟨hv.le, le_rfl, hvr.le⟩
  have hdata : EqOn (phiLam pExp φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le pExp hx.2]
  obtain ⟨hset, hΩ, hr, hφ⟩ := Bp225.bpDodp_vertexRemoved hΛ
    (by linarith : 0 < vStar / 2) (by linarith : vStar / 2 ≤ rIn)
    hdata hD hD₀.2
  have htw : 2 * (vStar / 2) = vStar := by ring
  rw [htw] at hset hΩ hr hφ
  have hbase : (D₀ ∩ domainOfDependence (vStar / 2)) \ {(vStar, vStar)} =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
    ext p
    constructor
    · exact fun hp => ⟨hp.1.2, hp.2⟩
    · intro hp
      have hpv : p.2 ≤ vStar := by have := hp.1.2.2; linarith
      have hpu : p.1 < vStar := by
        by_contra hn
        have he : p = (vStar, vStar) := Prod.ext (by linarith [hp.1.2.1])
          (by linarith [hp.1.2.1])
        exact hp.2 he
      refine ⟨⟨?_, hp.1⟩, hp.2⟩
      rw [hD₀.1]
      exact ⟨⟨hp.1.1, hp.1.2.1, hpv.trans hvr.le⟩, hpu⟩
  rw [hbase] at hset
  have hpD : ∀ p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)}, p ∈ D :=
    fun p hp => ((Set.ext_iff.mp hset p).mpr hp).1.1
  have hfield : ∀ p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)},
      Ω2 p = Ω0 p ∧ r p = r0 p ∧ φ p = φ0Dev p := by
    intro p hp
    have hh : p ∈ (D ∩ domainOfDependence (vStar / 2)) \ {(vStar, vStar)} :=
      ⟨⟨hpD p hp, hp.1⟩, hp.2⟩
    exact ⟨hΩ hh, hr hh, hφ hh⟩
  have hdiag : ∀ s ∈ Ico 0 vStar, (s, s) ∈ D := by
    intro s hs
    apply hpD
    exact ⟨⟨hs.1, le_rfl, by linarith [hs.2]⟩, fun he => hs.2.ne (congrArg Prod.fst he)⟩
  have hcurve : Tendsto (fun s : ℝ => (s, s)) (𝓝[<] vStar) (𝓝 (vStar, vStar)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ s in 𝓝[<] vStar, s ∈ Ico 0 vStar := by
    filter_upwards [Ioo_mem_nhdsLT hv] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hbnot : (vStar, vStar) ∉ D := by
    intro hb
    have hcont := hD.1.2.2.2.2.2.1.2.2.2.2.1.continuousOn (vStar, vStar) hb
    have hcurveD : Tendsto (fun s : ℝ => (s, s)) (𝓝[<] vStar) (𝓝[D] (vStar, vStar)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcurve, hevent.mono (fun s hs => hdiag s hs)⟩
    have hfinite := hcont.tendsto.comp hcurveD
    have heq : (fun s => φ (s, s)) =ᶠ[𝓝[<] vStar] (fun s => φ0Dev (s, s)) := by
      filter_upwards [hevent] with s hs
      exact (hfield (s, s) ⟨⟨hs.1, le_rfl, by linarith [hs.2]⟩,
        fun he => hs.2.ne (congrArg Prod.fst he)⟩).2.2
    exact not_tendsto_atTop_of_tendsto_nhds hfinite (hBlowup.congr' heq.symm)
  have hDu : ∀ p ∈ D, p.1 < vStar := by
    intro p hp
    by_contra hn
    exact hbnot (hD.1.2.2.2.1 p hp (vStar, vStar) hbT (not_lt.mp hn)
      ((not_lt.mp hn).trans (hD.1.2.1 hp).2.1))
  have hcenter : D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} := by
    ext p
    constructor
    · rintro ⟨hp, hc⟩
      exact ⟨(hD.1.2.1 hp).1, hDu p hp, hc⟩
    · rintro ⟨hp0, hpv, hc⟩
      have he : p = (p.1, p.1) := Prod.ext rfl hc.symm
      exact ⟨he ▸ hdiag p.1 ⟨hp0, hpv⟩, hc⟩
  have hcl : closure (D ∩ centerLine) ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ vStar ∧ p.1 = p.2} := by
    apply closure_minimal
    · intro p hp
      rw [hcenter] at hp
      exact ⟨hp.1, hp.2.1.le, hp.2.2⟩
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_eq continuous_fst continuous_snd))
  have hbcl : (vStar, vStar) ∈ closure (D ∩ centerLine) :=
    mem_closure_of_tendsto hcurve (hevent.mono (fun s hs => ⟨hdiag s hs, rfl⟩))
  have hendpoint : centerEndpoint D = {(vStar, vStar)} := by
    ext p
    constructor
    · intro hp
      have hh := hcl hp.1
      have hpv : p.1 = vStar := by
        by_contra hn
        exact hp.2 (hcenter ▸ (show 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2 from
          ⟨hh.1, lt_of_le_of_ne hh.2.1 hn, hh.2.2⟩))
      exact Prod.ext hpv (hh.2.2.symm.trans hpv)
    · intro hp
      have he : p = (vStar, vStar) := hp
      subst p
      exact ⟨hbcl, fun hh => hbnot hh.1⟩
  have hT : D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.2, fun he => hbnot (he ▸ hp.1)⟩
    · intro hp
      exact ⟨hpD p hp, hp.1⟩
  refine ⟨⟨hT, fun p hp => (hfield p hp).1, fun p hp => (hfield p hp).2.1,
    fun p hp => (hfield p hp).2.2⟩, ⟨hbnot, hcenter, hendpoint, ?_, ?_⟩, hDu, ?_⟩
  · refine ⟨⟨hbT, hbnot⟩, fun p hp => hpD p ?_⟩
    exact ⟨⟨hp.1.1.1, hp.1.1.2.1, by linarith [hp.1.2.2]⟩, hp.2⟩
  · intro he
    exact hbnot (he ▸ hbT)
  · intro u hu
    have hp : (u, vStar) ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} :=
      ⟨⟨hu.1, hu.2.le, by linarith⟩, fun he => hu.2.ne (congrArg Prod.fst he)⟩
    exact ⟨hpD _ hp, hfield _ hp⟩

/-- Graph node BP-CONE, general-p
background specialization of the landed cone proof. All four source clauses
are transported through the complete reduction proved above. -/
theorem bpCone_reduced {pExp : ℕ} {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hnotrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hblow : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hmass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (phiLam pExp φ₀ vStar lam) D Ω2 r φ) :
    ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2) := by
  have hline0 : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu
    rw [hD₀Dom]
    exact ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
  have hbg := bpCone_of_inputs hD₀.1 hΛ hvStar.1 hline0 hnotrap
    ⟨fun u hu => bpCone_massBound hΛ hD₀.1 (hline0 u hu) (hnotrap _ (hline0 u hu)), hmass⟩
  obtain ⟨⟨hT, hΩ, hr, -⟩, -, -, hline⟩ :=
    bpRed_background hΛ hvStar ⟨hD₀Dom, hD₀⟩ hblow lam hm
  have hpE : ∀ u ∈ Ico 0 vStar,
      (u, vStar) ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
    intro u hu
    exact ⟨⟨hu.1, hu.2.le, by linarith⟩, fun he => hu.2.ne (congrArg Prod.fst he)⟩
  have huEq : ∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) = partialU D₀ r0 (u, vStar) :=
    fun u hu => bpRed_partialU hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm hT hr (hpE u hu)
  have hvEq : ∀ u ∈ Ico 0 vStar, partialV D r (u, vStar) = partialV D₀ r0 (u, vStar) :=
    fun u hu => bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm hT hr (hpE u hu)
  have hmEq : ∀ u ∈ Ico 0 vStar,
      hawkingMass Λ D Ω2 r (u, vStar) = hawkingMass Λ D₀ Ω0 r0 (u, vStar) := by
    intro u hu
    simp only [hawkingMass, hΩ (hpE u hu), hr (hpE u hu), huEq u hu, hvEq u hu]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [hr (hpE u hu)]
    exact hbg.1.1 u hu
  · apply hbg.1.2.congr'
    filter_upwards [Ioo_mem_nhdsLT hvStar.1] with u hu
    exact (hr (hpE u ⟨hu.1.le, hu.2⟩)).symm
  · intro u hu
    rw [huEq u hu, hvEq u hu]
    exact hbg.2.1 u hu
  · intro u hu
    rw [hmEq u hu]
    exact hbg.2.2.1 u hu
  · intro u hu
    rw [hmEq u hu, hr (hpE u hu)]
    exact hbg.2.2.2 u hu

end CriticalCollapse.BpChainC.General
