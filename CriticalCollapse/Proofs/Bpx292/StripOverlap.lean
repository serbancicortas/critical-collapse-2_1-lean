module

public import CriticalCollapse.Proofs.Bpx292.ConeMatch
public import CriticalCollapse.Proofs.Bnc181.CentreRect

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- BP-EXIST-lam, step 3: the positive-radius
Goursat solution agrees with the background everywhere on the overlap below
`vStar`. The landed rectangle uniqueness theorem handles each closed
subrectangle, so no extension across a missing boundary is assumed. -/
theorem bpExistLam_stripOverlap {Λ R vStar v0 η : ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * R) (hv0 : 0 < v0)
    (hv0v : v0 < vStar) (hη : 0 < η) (hηv : η < v0)
    {φ₀ : ℝ → ℝ} (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R))
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) {ΩS rS φS : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Icc 0 η ×ˢ Icc v0 (2 * R)) ΩS rS φS)
    (hrpos : ∀ p ∈ Icc 0 η ×ˢ Icc v0 (2 * R), v0 / 4 ≤ rS p)
    (hleft : ∀ v ∈ Icc v0 (2 * R), ΩS (0, v) = Real.exp (coneLogLapse R (phiLam φ₀ vStar lam) v) ∧
      rS (0, v) = v / 2 ∧ φS (0, v) = phiLam φ₀ vStar lam (v / 2))
    (hbottom : ∀ u ∈ Icc 0 η, ΩS (u, v0) = Ω0 (u, v0) ∧ rS (u, v0) = r0 (u, v0) ∧
      φS (u, v0) = φ0Dev (u, v0)) :
    ∀ p ∈ Icc 0 η ×ˢ Icc v0 (2 * R), p.2 < vStar →
      ΩS p = Ω0 p ∧ rS p = r0 p ∧ φS p = φ0Dev p := by
  have hleft0 : ∀ v ∈ Icc v0 vStar, ΩS (0, v) = Ω0 (0, v) ∧
      rS (0, v) = r0 (0, v) ∧ φS (0, v) = φ0Dev (0, v) := by
    intro v hvI
    have hvT : v ∈ Icc v0 (2 * R) := ⟨hvI.1, hvI.2.trans hvr.le⟩
    have hc := bpExistLam_coneData_agrees hv hvr hφ₀ hd0 lam ⟨hv0.le.trans hvI.1, hvI.2⟩
    have hr := congrArg Prod.fst hc
    have hΩ := congrArg (fun t => t.2.1) hc
    have hφ := congrArg (fun t => t.2.2) hc
    change v / 2 = r0 (0, v) at hr
    change coneLogLapse R (phiLam φ₀ vStar lam) v = Real.log (Ω0 (0, v)) at hΩ
    change phiLam φ₀ vStar lam (v / 2) = φ0Dev (0, v) at hφ
    have hpD : (0, v) ∈ D₀ := hd0.2.2.2.2.1 ⟨rfl, hv0.le.trans hvI.1, hvT.2⟩
    have hpΩ := hd0.2.2.2.2.2.1.2.2.2.2.2.1 _ hpD
    obtain ⟨h1, h2, h3⟩ := hleft v hvT
    exact ⟨by rw [h1, hΩ, Real.exp_log hpΩ], h2.trans hr, h3.trans hφ⟩
  intro p hp hpv
  by_cases hpu0 : p.1 = 0
  · have he : p = (0, p.2) := Prod.ext hpu0 rfl
    rw [he]
    exact hleft0 p.2 ⟨hp.2.1, hpv.le⟩
  by_cases hpv0 : p.2 = v0
  · have he : p = (p.1, v0) := Prod.ext rfl hpv0
    rw [he]
    exact hbottom p.1 hp.1
  have hpu : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hpu0)
  have hpv' : v0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hpv0)
  let Q := Icc 0 p.1 ×ˢ Icc v0 p.2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hpu).prod (uniqueDiffOn_Icc hpv')
  have hQS : Q ⊆ Icc 0 η ×ˢ Icc v0 (2 * R) := by
    intro q hq
    exact ⟨⟨hq.1.1, hq.1.2.trans hp.1.2⟩, hq.2.1, hq.2.2.trans hp.2.2⟩
  have hQD : Q ⊆ D₀ := by
    intro q hq
    rw [hD₀Dom]
    exact ⟨⟨hq.1.1, (hq.1.2.trans hp.1.2).trans (hηv.le.trans hq.2.1),
      hq.2.2.trans hp.2.2⟩, (hq.1.2.trans hp.1.2).trans_lt (hηv.trans hv0v)⟩
  have h0pos : ∀ q ∈ Q, 0 < r0 q := by
    intro q hq
    have hh := hd0.2.2.2.2.2.2.1 q (hQD hq)
    apply lt_of_le_of_ne hh.1
    intro he
    have hc : q.1 = q.2 := hh.2.mp he.symm
    linarith [(hQS hq).1.2, (hQS hq).2.1]
  have hh := Bnc181.bnc04_rectangle_eq (u₀ := 0) (u₁ := p.1) (v₀ := v0) (v₁ := p.2) hpu.ne hpv'.ne
    (Model2.isDoubleNullSolution_mono hs hQS hQ)
    (Model2.isDoubleNullSolution_mono hd0.2.2.2.2.2.1 hQD hQ)
    (by simpa only [uIcc_of_le hpu.le, uIcc_of_le hpv'.le] using (Subset.rfl : Q ⊆ Q))
    (fun q hq => lt_of_lt_of_le (by linarith : 0 < v0 / 4)
      (hrpos q (hQS (by simpa only [uIcc_of_le hpu.le, uIcc_of_le hpv'.le] using hq))))
    (fun q hq => h0pos q (by simpa only [uIcc_of_le hpu.le, uIcc_of_le hpv'.le] using hq))
    (fun v hvI => by
      rw [uIcc_of_le hpv'.le] at hvI
      exact hleft0 v ⟨hvI.1, hvI.2.trans hpv.le⟩)
    (fun u huI => by
      rw [uIcc_of_le hpu.le] at huI
      exact hbottom u ⟨huI.1, huI.2.trans hp.1.2⟩)
  exact hh p (by simpa only [uIcc_of_le hpu.le, uIcc_of_le hpv'.le] using
    (show p ∈ Q from ⟨⟨hp.1.1, le_rfl⟩, hp.2.1, le_rfl⟩))

end CriticalCollapse.Bpx292
