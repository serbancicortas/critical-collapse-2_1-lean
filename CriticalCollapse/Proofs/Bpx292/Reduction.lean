module

public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Proofs.Bp225.Dodp
public import CriticalCollapse.Model.CenterEndpoint
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Model.SingularBoundary

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology Geom

/-- Graph node BP-RED: reduction to the background,
including exclusion of the vertex by continuity and centre blow-up. The open
B0 predecessors occur as their source conclusions; existence is unnecessary
here because a maximal development is already part of the node contract. -/
theorem bpRed_background {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀ : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar} ∧
      IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hBlowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :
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
  have hdata : EqOn (phiLam φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le 5 hx.2]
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


/-- Graph node BP-RED, with every open
predecessor as its complete source conclusion. B0-ALLMAX and the zero member
of BP-EXIST-lam identify a maximal background; B0-BDRY records the full
background boundary statement, and B0-BLOWUP includes its centre formula. -/
theorem bpRed_of_inputs {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (BP_EXIST_lam : ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) ∧
      ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D' Ω2' r' φ' →
          D' = D ∧ EqOn Ω2' Ω2 D ∧ EqOn r' r D ∧ EqOn φ' φ D)
    (B0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ₀ D Ω2 r φ →
      D = D₀ ∧ EqOn Ω2 Ω0 D₀ ∧ EqOn r r0 D₀ ∧ EqOn φ φ0Dev D₀)
    (B0_BDRY :
      closure D₀ \ D₀ = {vStar} ×ˢ Icc vStar (2 * rIn) ∧
      centerEndpoint D₀ = {(vStar, vStar)} ∧
      IsFirstSingularPoint rIn D₀ (vStar, vStar) ∧
      (vStar, vStar) ≠ (2 * rIn, 2 * rIn) ∧ FormsSingularity rIn D₀ ∧
      (centralSingularBoundary D₀ = {vStar} ×ˢ Ioc vStar (2 * rIn) ∧
        (centralSingularBoundary D₀).Nonempty ∧ (vStar, 2 * rIn) ∈ centralSingularBoundary D₀) ∧
      singularBoundary rIn D₀ = ∅ ∧
      D₀ ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn} = Ico 0 vStar ×ˢ {2 * rIn})
    (c : ℝ) (fInv : ℝ → ℝ)
    (B0_BLOWUP : (∀ s ∈ Ico 0 vStar, φ0Dev (s, s) = -c * Real.log (-fInv s)) ∧
      Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :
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
  obtain ⟨E, ΩE, rE, φE, hmE, -⟩ := (BP_EXIST_lam 0).2
  have hdatum0 : phiLam φ₀ vStar 0 = φ₀ := by
    funext x
    simp [phiLam]
  rw [hdatum0] at hmE
  have hmE0 := hmE
  obtain ⟨he, hΩ, hr, hφ⟩ := B0_ALLMAX E ΩE rE φE hmE0
  subst E
  have hm0 := Gt21Fix188.isMaximalDevelopment_congr hΩ hr hφ hmE0
  have _ := B0_BDRY.2.1
  exact bpRed_background hΛ hvStar ⟨hD₀Dom, hm0⟩ B0_BLOWUP.2 lam hD

end CriticalCollapse.Bpx292
