module

public import CriticalCollapse.Proofs.Bpx292.Reduction
public import CriticalCollapse.Proofs.BpChainC.GeneralData

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Prio17
open Set Filter Topology Geom Bpx292

/-- Graph node BP-RED, unconditional agreement clauses ( and L.335): the full vertex-removed small triangle and all three
fields agree, and the incoming cone is contained in the development with
all three background fields. These parts require no centre blow-up input. -/
theorem bpRed_agreement {p : ℕ} {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀ : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar} ∧
      IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn (BpChainC.General.phiLam p φ₀ vStar lam) D Ω2 r φ) :
    ((D ∩ domainOfDependence (vStar / 2)) \ {(vStar, vStar)} =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar)) := by
  have hv := hvStar.1
  have hvr := hvStar.2
  have hbT : (vStar, vStar) ∈ domainOfDependence rIn := ⟨hv.le, le_rfl, hvr.le⟩
  have hdata : EqOn (BpChainC.General.phiLam p φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [BpChainC.General.phiLam, Chi.profile_eq_zero_of_le p hx.2]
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
  refine ⟨⟨hset, fun p hp => (hfield p hp).1,
    fun p hp => (hfield p hp).2.1, fun p hp => (hfield p hp).2.2⟩, ?_⟩
  intro u hu
  have hp : (u, vStar) ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} :=
    ⟨⟨hu.1, hu.2.le, by linarith⟩, fun he => hu.2.ne (congrArg Prod.fst he)⟩
  exact ⟨hpD _ hp, hfield _ hp⟩

/-- Graph node BP-RED(a), source one-sided derivative consequence
: all first within-domain derivatives of all
three fields agree on the small vertex-removed triangle, including its
incoming-cone edge. No vertex exclusion or derivative premise is assumed. -/
theorem bpRed_firstDerivatives {p : ℕ} {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀ : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar} ∧
      IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn (BpChainC.General.phiLam p φ₀ vStar lam) D Ω2 r φ) :
    ∀ q ∈ domainOfDependence (vStar / 2) \ {(vStar,vStar)},
      (partialU D Ω2 q = partialU D₀ Ω0 q ∧ partialV D Ω2 q = partialV D₀ Ω0 q) ∧
      (partialU D r q = partialU D₀ r0 q ∧ partialV D r q = partialV D₀ r0 q) ∧
      (partialU D φ q = partialU D₀ φ0Dev q ∧ partialV D φ q = partialV D₀ φ0Dev q) := by
  have ha := bpRed_agreement hΛ hvStar hD₀ lam hD
  let Q := domainOfDependence (vStar / 2) \ {(vStar,vStar)}
  have hQ : UniqueDiffOn ℝ Q :=
    (CentreExt.uniqueDiffOn_centreTriangle (show 0 < 2 * (vStar / 2) by linarith [hvStar.1])).inter
      isOpen_compl_singleton
  have hQD : Q ⊆ D := by
    intro q hq
    exact (ha.1.1.symm ▸ hq : q ∈ (D ∩ domainOfDependence (vStar / 2)) \ {(vStar,vStar)}).1.1
  have hQD₀ : Q ⊆ D₀ := by
    intro q hq
    rw [hD₀.1]
    have hqv : q.2 ≤ vStar := by have := hq.1.2.2; linarith
    have hqu : q.1 < vStar := by
      by_contra hn
      exact hq.2 (Prod.ext (by linarith [hq.1.2.1]) (by linarith [hq.1.2.1]))
    exact ⟨⟨hq.1.1,hq.1.2.1,hqv.trans hvStar.2.le⟩,hqu⟩
  have heq {f g : ℝ × ℝ → ℝ} (he : EqOn f g Q)
      (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D₀) :
      ∀ q ∈ Q, partialU D f q = partialU D₀ g q ∧ partialV D f q = partialV D₀ g q := by
    intro q hq
    constructor
    · calc
        partialU D f q = partialU Q f q := (Model2.partialU_subset hQD hQ hq (hf q (hQD hq))).symm
        _ = partialU Q g q := Calc.partialU_congr he hq
        _ = partialU D₀ g q := Model2.partialU_subset hQD₀ hQ hq (hg q (hQD₀ hq))
    · calc
        partialV D f q = partialV Q f q := (Model2.partialV_subset hQD hQ hq (hf q (hQD hq))).symm
        _ = partialV Q g q := Calc.partialV_congr he hq
        _ = partialV D₀ g q := Model2.partialV_subset hQD₀ hQ hq (hg q (hQD₀ hq))
  have hs := hD.1.2.2.2.2.2.1
  have hs₀ := hD₀.2.1.2.2.2.2.2.1
  intro q hq
  exact ⟨heq ha.1.2.1 (hs.2.2.1.differentiableOn (by norm_num))
      (hs₀.2.2.1.differentiableOn (by norm_num)) q hq,
    heq ha.1.2.2.1 (hs.2.2.2.1.differentiableOn (by norm_num))
      (hs₀.2.2.2.1.differentiableOn (by norm_num)) q hq,
    heq ha.1.2.2.2 (hs.2.2.2.2.1.differentiableOn (by norm_num))
      (hs₀.2.2.2.2.1.differentiableOn (by norm_num)) q hq⟩

end CriticalCollapse.Prio17
