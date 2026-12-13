module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.RrChainA
open MeasureTheory Set DoubleNull Rij276

/-- R63B-4 K5c and RR-F1-L1 at order two. Differentiating the
first-jet lapse equation gives the exact scalar-product and cosmological
terms in the signed transport forcing. Each derivative is within the
same solution domain. -/
theorem rrF1L1_secondJetForcing {S : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r φ OG rG φG : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ S O r φ)
    (hsG : IsDoubleNullSolution 3 0 S OG rG φG)
    {p : ℝ × ℝ} (hp : p ∈ S) (hcl : p ∈ closure (interior S)) :
    let L := fun q => Real.log (O q)-Real.log (OG q)
    partialU S (partialV S (partialV S L)) p =
      -(partialV S (partialU S φ) p * partialV S φ p +
        partialU S φ p * partialV S (partialV S φ) p -
        (partialV S (partialU S φG) p * partialV S φG p +
          partialU S φG p * partialV S (partialV S φG) p)) +
        (Λ/2)*partialV S O p := by
  intro L
  have hL : ContDiffOn ℝ 3 L S :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne'))
  have hLV : ContDiffOn ℝ 2 (partialV S L) S := contDiffOn_partialV hL hs.2.1
  have hc := partialUV_comm_withinAt hs.2.1 hp (hLV p hp) hcl
  change partialU S (partialV S (partialV S L)) p =
    partialV S (partialU S (partialV S L)) p at hc
  rw [hc]
  let P := fun q => partialU S φ q * partialV S φ q
  let PG := fun q => partialU S φG q * partialV S φG q
  let F := fun q => -(P q-PG q)+(Λ/2)*O q
  have hforce : EqOn (partialU S (partialV S L)) F S := by
    intro q hq
    exact rrF1L1_firstJetForcing (LocRi191.gtContU_solution_two hs)
      (LocRi191.gtContU_solution_two hsG) hq
  rw [partialV_congr hforce hp]
  have hU : DifferentiableWithinAt ℝ (partialU S φ) S p :=
    differentiableWithinAt_partialU (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hV : DifferentiableWithinAt ℝ (partialV S φ) S p :=
    differentiableWithinAt_partialV (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hUG : DifferentiableWithinAt ℝ (partialU S φG) S p :=
    differentiableWithinAt_partialU (hsG.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hVG : DifferentiableWithinAt ℝ (partialV S φG) S p :=
    differentiableWithinAt_partialV (hsG.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp
  have hO := hs.2.2.1.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0) p hp
  have hF : HasFDerivWithinAt F _ S p :=
    (((hU.hasFDerivWithinAt.mul hV.hasFDerivWithinAt).sub
      (hUG.hasFDerivWithinAt.mul hVG.hasFDerivWithinAt)).neg.add
        (hO.hasFDerivWithinAt.const_mul (Λ/2)))
  rw [partialV_eq_of_hasFDerivWithinAt hF (hs.2.1 p hp)]
  simp [partialV,partialU]
  ring

/-- RR-F1-L1 and Table T2-L2. With the exact second-jet boundary
value, transport the signed correction along the incoming segment and
retain the mismatch in the cosmological shift. -/
theorem rrF1L1_secondJetShiftedTransport {S : Set (ℝ × ℝ)} {Λ u b v eps bg anomaly : ℝ}
    {O r φ OG rG φG : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ S O r φ)
    (hsG : IsDoubleNullSolution 3 0 S OG rG φG)
    (hub : u ≤ b)
    (hseg : ∀ t ∈ Icc u b, (t,v) ∈ S ∩ closure (interior S)) :
    let L := fun q => Real.log (O q)-Real.log (OG q)
    let jet := partialV S (partialV S L)
    let F := fun q =>
      -(partialV S (partialU S φ) q * partialV S φ q +
        partialU S φ q * partialV S (partialV S φ) q -
        (partialV S (partialU S φG) q * partialV S φG q +
          partialU S φG q * partialV S (partialV S φG) q)) +
        (Λ/2)*partialV S O q
    jet (b,v) = (1-eps)^2*bg+anomaly →
    jet (u,v)+Λ/2-anomaly = (1-eps)^2*(bg+Λ/2)+eps*(2-eps)*Λ/2 -
      ∫ t in u..b, F (t,v) := by
  intro L jet F hBoundary
  have hL : ContDiffOn ℝ 3 L S :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne'))
  have hJet : ContDiffOn ℝ 1 jet S :=
    contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hL hs.2.1) hs.2.1
  have hIntegral := Energy2.integral_partialU_segment hs.2.1 hJet
    (a := u) (b := b) (V := v) (fun t ht => (hseg t (by simpa only [uIcc_of_le hub] using ht)).1)
  have hForce : (∫ t in u..b, partialU S jet (t,v)) = ∫ t in u..b, F (t,v) := by
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨hmem,hclosure⟩ := hseg t (by simpa only [uIcc_of_le hub] using ht)
    exact rrF1L1_secondJetForcing hs hsG hmem hclosure
  rw [← hForce,hIntegral,hBoundary]
  ring

/-- R63B-4 K6c and RR-F1-L1 at order three. In the differentiated
wave order, the third-jet forcing is the second outgoing derivative
of the scalar product plus the cosmological term. This order uses
only the derivatives supplied by the C3 solution and the wave equation. -/
theorem rrF1L1_thirdJetForcingWaveOrder {S : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r φ OG rG φG : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ S O r φ)
    (hsG : IsDoubleNullSolution 3 0 S OG rG φG)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    let L := fun q => Real.log (O q)-Real.log (OG q)
    let P := fun q => partialU S φ q * partialV S φ q
    let PG := fun q => partialU S φG q * partialV S φG q
    partialV S (partialV S (partialU S (partialV S L))) p =
      -(partialV S (partialV S P) p-partialV S (partialV S PG) p) +
        (Λ/2)*partialV S (partialV S O) p := by
  intro L P PG
  let F := fun q => -(P q-PG q)+(Λ/2)*O q
  have hD := hs.2.1
  have hforce : EqOn (partialU S (partialV S L)) F S := by
    intro q hq
    exact rrF1L1_firstJetForcing (LocRi191.gtContU_solution_two hs)
      (LocRi191.gtContU_solution_two hsG) hq
  have hP : ContDiffOn ℝ 2 P S :=
    (contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hD).mul (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hD)
  have hPG : ContDiffOn ℝ 2 PG S :=
    (contDiffOn_partialU (n := 2) hsG.2.2.2.2.1 hD).mul (contDiffOn_partialV (n := 2) hsG.2.2.2.2.1 hD)
  have hO : ContDiffOn ℝ 2 O S := hs.2.2.1.of_le (by norm_num)
  have hLinear {a b o : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ S)
      (ha : DifferentiableWithinAt ℝ a S q) (hb : DifferentiableWithinAt ℝ b S q)
      (ho : DifferentiableWithinAt ℝ o S q) :
      partialV S (fun z => -(a z-b z)+(Λ/2)*o z) q =
        -(partialV S a q-partialV S b q)+(Λ/2)*partialV S o q := by
    have hh : HasFDerivWithinAt (fun z => -(a z-b z)+(Λ/2)*o z) _ S q :=
      ((ha.hasFDerivWithinAt.sub hb.hasFDerivWithinAt).neg).add
        (ho.hasFDerivWithinAt.const_mul (Λ/2))
    rw [partialV_eq_of_hasFDerivWithinAt hh (hD q hq)]
    simp [partialV]
  have hF : EqOn (partialV S F) (fun q =>
      -(partialV S P q-partialV S PG q)+(Λ/2)*partialV S O q) S := by
    intro q hq
    exact hLinear hq (hP.differentiableOn (by norm_num) q hq)
      (hPG.differentiableOn (by norm_num) q hq) (hO.differentiableOn (by norm_num) q hq)
  have h1 : EqOn (partialV S (partialU S (partialV S L))) (partialV S F) S :=
    fun q hq => partialV_congr hforce hq
  rw [partialV_congr h1 hp,partialV_congr hF hp]
  exact hLinear hp (differentiableWithinAt_partialV hP hD hp)
    (differentiableWithinAt_partialV hPG hD hp) (differentiableWithinAt_partialV hO hD hp)

end CriticalCollapse.RrChainA
