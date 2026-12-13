module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.Riixi300.RiiXi
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem Riixi300 RrChainC EpsChainB

/-- RR-64-B1 (RR64B-CLOSE §3). A covered physical test past contains
the complete curved predecessor set used by the radius and lapse
transports at each of its first-strip points. -/
theorem rr64b1_coveredPhysicalPast {c Λ eps uIn : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) {P G : Set (ℝ × ℝ)} (hG : IsBPast P G) :
    let d := cEps c eps
    let S := firstStrip c Λ uIn eps
    S ⊆ P → ∀ p ∈ S ∩ G, regionIIBootXi d Λ uIn p.1 p.2 ⊆ S ∩ G := by
  intro d S hSP p hp q hq
  have ht := uEps_neg he
  have hv := hp.1.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hd ht)
  have hEnd : uCurve d Λ p.2 ≤ uEps eps := by
    have hCap : vCurve d Λ (uEps eps) < 0 := xi_vCurve_neg_of_neg hd hΛ ht
    have hOrder := (xi_vCurve_le_iff_le_uCurve hd hΛ
      (xi_uCurve_neg_of_neg hd hΛ hv) hCap).1
    rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hd) hΛ hv,
      Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ ht] at hOrder
    apply hOrder
    rw [← Eps290.vCurveEps_eq_vCurve c Λ eps]
    exact hp.1.2
  have hqS : q ∈ S := by
    refine ⟨⟨hq.1.1,hq.2.2.1.trans hEnd,?_,hq.1.2.2.2.le⟩,hq.2.2.2.trans hp.1.2⟩
    rw [Eps290.vCurveEps_eq_vCurve]
    exact hq.1.2.2.1
  exact ⟨hqS,hG.2 p hp.2 q (hSP hqS) ⟨hq.2.1,hq.2.2.2⟩⟩

/-- RR-64-B1 (RR64B-CLOSE §3.3). The pointwise weak A1 and A2
energies on a past-stable power image give the bulk A1 bound
and all the incoming A2 fiber bounds on each curved past. -/
theorem rr64b1_coveredWeakEnergyFibers {uIn t K β a δ₁ δ₂ : ℝ}
    (ht : t < 0) (hK : 0 < K) (hβ : 0 < β)
    {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let Q := fun p : ℝ × ℝ =>
      {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
    T ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC t} →
    (∀ p ∈ T, Q p ⊆ T) →
    (∀ p ∈ T, (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
      (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(MeasureTheory.volume.prod MeasureTheory.volume)) ≤ |p.1|^δ₁ ∧
      (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
    ∀ p ∈ T,
      (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(MeasureTheory.volume.prod MeasureTheory.volume)) ≤ |p.1|^δ₁ ∧
      (∀ W ∈ Icc (VC p.1) p.2, (∫ x in p.1..uC W, |x|^a*(f (x,W))^2) ≤ |p.1|^δ₂) := by
  intro VC uC Q hT hPast hEnergy p hp
  have hp' := hT hp
  have hFlux : 0 ≤ ∫ W in VC p.1..p.2, (g (p.1,W))^2 :=
    intervalIntegral.integral_nonneg hp'.2.2.1 (fun W _ => sq_nonneg _)
  refine ⟨(le_add_of_nonneg_left hFlux).trans (hEnergy p hp).1,?_⟩
  obtain ⟨s,⟨hs,hsV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hp'
  have hs' : uC p.2 = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ
    (hs.2.trans_lt ht) hsV
  intro W hW
  have hpW : (p.1,W) ∈ T := hPast p hp ⟨⟨le_rfl,hs'.symm ▸ hs.1⟩,hW.1,hW.2⟩
  exact (hEnergy (p.1,W) hpW).2

end CriticalCollapse.RrChainD
