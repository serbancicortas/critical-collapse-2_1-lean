module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTransport
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory DoubleNull RiiOwnerC

/-- Calculus for arXiv v1 L.1852: the second lapse jet is reconstructed from
its first two logarithmic jets on the frozen within-domain carrier. -/
theorem lapse_second_from_log {D : Set (ℝ × ℝ)} {O : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hO : ContDiffOn ℝ 2 O D)
    (hpos : ∀ p ∈ D, 0 < O p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D O) p = O p *
      (partialV D (partialV D (fun q => Real.log (O q))) p+
        (partialV D (fun q => Real.log (O q)) p)^2) := by
  let l := fun q => Real.log (O q)
  have hl : ContDiffOn ℝ 2 l D := hO.log (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D O) (fun q => O q*partialV D l q) D := by
    intro q hq
    dsimp only [l]
    rw [GT03.partialV_log (hD q hq) (hO.differentiableOn (by norm_num) q hq)
      (hpos q hq).ne']
    field_simp [(hpos q hq).ne']
  rw [partialV_congr he hp,partialV_mul (hD p hp)
    (hO.differentiableOn (by norm_num) p hp)
    ((contDiffOn_partialV (n:=1) hl hD).differentiableOn (by norm_num) p hp),he hp]
  dsimp only [l]
  ring

/-- Literal cancelled transport formula at arXiv v1 L.1852--1813. The
combined jet is differentiated at fixed u and then integrated horizontally. -/
theorem combinedThird_transport_integral {D : Set (ℝ × ℝ)} {Λ c u a V : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 4 Λ D O r φ)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    let J := fun q => Real.log (O q)+2*c*φ q
    (partialV D)^[3] J (u,V) = (partialV D)^[3] J (a,V)+
      ∫ t in a..u, partialU D ((partialV D)^[3] J) (t,V) := by
  intro J
  have hJ : ContDiffOn ℝ 4 J D :=
    (h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')).add
      (contDiffOn_const.mul h.2.2.2.2.1)
  have h3 : ContDiffOn ℝ 1 ((partialV D)^[3] J) D :=
    contDiffOn_partialV (contDiffOn_partialV (contDiffOn_partialV hJ h.2.1) h.2.1) h.2.1
  exact RiiOwnerB.partialU_integral h.2.1 h3 hua hseg

/-- Continuous-coefficient reconstruction of the cancelled transport
source for arXiv v1 L.1872. Every derivative remains on the original carrier;
the extension fields are only used in algebraic products and quotients. -/
theorem combinedThird_source_extension {D Q : Set (ℝ × ℝ)} {Λ c : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 4 Λ D O r φ)
    (hcl : D ⊆ closure (interior D)) (hDQ : D ⊆ Q)
    {R Ru Rv Ruv Rvv Ruvv Rvvv Pu Pv Puv Pvv Puvv Pvvv W Lv Lvv : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R Q) (hRu : ContinuousOn Ru Q) (hRv : ContinuousOn Rv Q)
    (hRuv : ContinuousOn Ruv Q) (hRvv : ContinuousOn Rvv Q)
    (hRuvv : ContinuousOn Ruvv Q) (hRvvv : ContinuousOn Rvvv Q)
    (hPu : ContinuousOn Pu Q) (hPv : ContinuousOn Pv Q) (hPuv : ContinuousOn Puv Q)
    (hPvv : ContinuousOn Pvv Q) (hPuvv : ContinuousOn Puvv Q) (hPvvv : ContinuousOn Pvvv Q)
    (hW : ContinuousOn W Q) (hLv : ContinuousOn Lv Q) (hLvv : ContinuousOn Lvv Q)
    (hpos : ∀ p ∈ Q, R p ≠ 0)
    (eR : EqOn R r D) (eRu : EqOn Ru (partialU D r) D)
    (eRv : EqOn Rv (partialV D r) D) (eRuv : EqOn Ruv (partialU D (partialV D r)) D)
    (eRvv : EqOn Rvv (partialV D (partialV D r)) D)
    (eRuvv : EqOn Ruvv (partialU D (partialV D (partialV D r))) D)
    (eRvvv : EqOn Rvvv (partialV D (partialV D (partialV D r))) D)
    (ePu : EqOn Pu (partialU D φ) D) (ePv : EqOn Pv (partialV D φ) D)
    (ePuv : EqOn Puv (partialU D (partialV D φ)) D)
    (ePvv : EqOn Pvv (partialV D (partialV D φ)) D)
    (ePuvv : EqOn Puvv (partialU D (partialV D (partialV D φ))) D)
    (ePvvv : EqOn Pvvv (partialV D (partialV D (partialV D φ))) D)
    (eW : EqOn W O D) (eLv : EqOn Lv (partialV D (fun p => Real.log (O p))) D)
    (eLvv : EqOn Lvv (partialV D (partialV D (fun p => Real.log (O p)))) D) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G Q ∧
      EqOn G (partialU D ((partialV D)^[3] (fun q => Real.log (O q)+2*c*φ q))) D := by
  let G := fun p => (Λ/2)*W p*(Lvv p+(Lv p)^2)-
    (Pu p+c*Ru p/R p)*Pvvv p-(Puvv p+c*Ruvv p/R p)*Pv p-
    (2*Puv p+2*c*Ruv p/R p)*Pvv p-(5*c*Rv p/R p)*Puvv p-
    (4*c*Rvv p/R p)*Puv p-(c*Rvvv p/R p)*Pu p
  refine ⟨G,?_,?_⟩
  · exact (((((((hW.const_mul (Λ/2)).mul (hLvv.add (hLv.pow 2))).sub
      ((hPu.add ((hRu.const_mul c).div hR hpos)).mul hPvvv)).sub
      ((hPuvv.add ((hRuvv.const_mul c).div hR hpos)).mul hPv)).sub
      (((hPuv.const_mul 2).add ((hRuv.const_mul (2*c)).div hR hpos)).mul hPvv)).sub
      (((hRv.const_mul (5*c)).div hR hpos).mul hPuvv)).sub
      (((hRvv.const_mul (4*c)).div hR hpos).mul hPuv)).sub
      (((hRvvv.const_mul c).div hR hpos).mul hPu)
  · intro p hp
    dsimp only [G]
    rw [eR hp,eRu hp,eRv hp,eRuv hp,eRvv hp,eRuvv hp,eRvvv hp,
      ePu hp,ePv hp,ePuv hp,ePvv hp,ePuvv hp,ePvvv hp,eW hp,eLv hp,eLvv hp,
      lapseThird_combined_source h hcl hp (by rw [← eR hp]; exact hpos p (hDQ hp))]
    rw [lapse_second_from_log h.2.1 (h.2.2.1.of_le (by norm_num)) h.2.2.2.2.2.1 hp]
    ring

end CriticalCollapse.B0ChainARecovery.Prio3
