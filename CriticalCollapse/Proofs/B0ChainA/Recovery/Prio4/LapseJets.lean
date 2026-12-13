module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTransport

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set DoubleNull

/-- The second lapse jet expressed in its logarithmic jets, used in the
cancelled transport at arXiv v1 L.1852. All derivatives use the same domain. -/
theorem lapseSecond_from_log {D : Set (ℝ × ℝ)} {O : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hO : ContDiffOn ℝ 2 O D)
    (hpos : ∀ p ∈ D, 0 < O p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D O) p = O p *
      (partialV D (partialV D (fun q => Real.log (O q))) p +
        (partialV D (fun q => Real.log (O q)) p)^2) := by
  let l := fun q => Real.log (O q)
  have hl : ContDiffOn ℝ 2 l D := hO.log (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D O) (fun q => O q*partialV D l q) D := by
    intro q hq
    dsimp only [l]
    rw [GT03.partialV_log (hD q hq)
      (hO.differentiableOn (by norm_num) q hq) (hpos q hq).ne']
    field_simp [(hpos q hq).ne']
  rw [partialV_congr he hp,partialV_mul (hD p hp)
    (hO.differentiableOn (by norm_num) p hp)
    ((contDiffOn_partialV (n:=1) hl hD).differentiableOn (by norm_num) p hp),he hp]
  change _ = O p*(partialV D (partialV D l) p+(partialV D l p)^2)
  ring

/-- Exact horizontal representation of the cancelled third jet in
arXiv v1 L.1852--1813, obtained before taking absolute values. -/
theorem combinedThird_horizontal_integral {D : Set (ℝ × ℝ)} {Λ c u a V : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 4 Λ D O r φ)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    let J := fun q => Real.log (O q)+2*c*φ q
    ((partialV D)^[3] J) (u,V) = ((partialV D)^[3] J) (a,V) +
      ∫ t in a..u, partialU D ((partialV D)^[3] J) (t,V) := by
  intro J
  have hJ : ContDiffOn ℝ 4 J D :=
    (h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')).add
      (contDiffOn_const.mul h.2.2.2.2.1)
  have hj : ContDiffOn ℝ (1:ℕ) ((partialV D)^[3] J) D := by
    have H := contDiffOn_partialV (n:=1) (contDiffOn_partialV (n:=2) (contDiffOn_partialV (n:=3) hJ h.2.1) h.2.1) h.2.1
    exact H
  exact RiiOwnerB.partialU_integral h.2.1 hj hua hseg

end CriticalCollapse.B0ChainARecovery.Prio4
