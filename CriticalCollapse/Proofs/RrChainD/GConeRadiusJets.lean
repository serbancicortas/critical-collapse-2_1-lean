module

public import CriticalCollapse.Proofs.RrChainD.GTraceJets
public import CriticalCollapse.Proofs.RrChainD.RadiusThirdWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe

/-- STRIP2-CLOSE §§3.1 and 4.3–4.5. The background Raychaudhuri equation
gives both higher radius data jets directly from the first radius
comparison, first two scalar jets and first two lapse jets. The
closed source cone derivatives, including both endpoints, are the
same jets as the background frozen partial derivatives. -/
theorem strip2G_coneRadiusJets
    {uEnd eps Λ vC VC V0 V a m K C : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) (hT1 : |uEnd| ≤ 1) (hV1 : |V| ≤ 1)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hwidth : |V|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2)) :
    let T := |uEnd|
    let W := |V|
    let I := Icc VC V0
    let R := fun x => E.radius (uEnd,x)
    let F := fun x => E.phi (uEnd,x)
    let L := fun x => Real.log (E.OmegaSq (uEnd,x))
    let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let R3 := T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
    |R V| ≤ C*T →
    partialV E.domain E.radius (uEnd,V) ≤ C*(T^(a+2)+W^(2*m-1)) →
    |iteratedDerivWithin 1 F I V| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) →
    |iteratedDerivWithin 2 F I V| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) →
    |iteratedDerivWithin 1 L I V| ≤ C*(T^(a+1)+W^(m-1-m/(a+2))) →
    |iteratedDerivWithin 2 L I V| ≤ C*(T^(2*a+2)+W^(m-2-m/(a+2))) →
    let B := max C (2*(C^2+C^3))
    |iteratedDerivWithin 2 R I V| ≤ B*R2 ∧
    |iteratedDerivWithin 3 R I V| ≤ (5*B^2+72*B^3*K^6)*R3 := by
  intro T W I R F L R2 R3 hr hRv hf hff hl hll B
  have hT : 0 < T := abs_pos.mpr D.ha.ne
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCB : C ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := hC0.trans hCB
  have hN (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j R I V = ((partialV E.domain)^[j] E.radius) (uEnd,V) :=
    strip2G_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.1 E.cone hj V hV
  have hF (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j F I V = ((partialV E.domain)^[j] E.phi) (uEnd,V) :=
    strip2G_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.2.1 E.cone hj V hV
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (E.OmegaSq p)) E.domain :=
    E.solution.2.2.1.log (fun p hp => (E.solution.2.2.2.2.2.1 p hp).ne')
  have hL (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j L I V =
        ((partialV E.domain)^[j] (fun p => Real.log (E.OmegaSq p))) (uEnd,V) :=
    strip2G_traceJets E.hVCV0 E.solution.2.1 hLog E.cone hj V hV
  rw [hF 1 (by norm_num)] at hf
  rw [hF 2 (by norm_num)] at hff
  rw [hL 1 (by norm_num)] at hl
  rw [hL 2 (by norm_num)] at hll
  have hRV : |partialV E.domain E.radius (uEnd,V)| ≤ C*(T^(a+2)+W^(2*m-1)) := by
    rwa [abs_of_pos (E.dRadius_pos V hV)]
  have H2 := strip2G_radiusSecondBound E.solution (E.cone V hV) hT hT1 hV1
    (by linarith only [ha]) hm hC0 hRV hl hr hf
  have boost {x F : ℝ} (h : x ≤ C*F) (hF : 0 ≤ F) : x ≤ B*F :=
    h.trans (mul_le_mul_of_nonneg_right hCB hF)
  have H2' : |partialV E.domain (partialV E.domain E.radius) (uEnd,V)| ≤ B*R2 :=
    H2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ R2))
  have H3 := strip2G_radiusThirdBound E.solution (E.cone V hV) hT hT1 hV1 ha hm hK hB0 hwidth
    (boost hRV (by positivity)) H2' (boost hl (by positivity))
    (boost hll (by positivity)) (boost hr (abs_nonneg _))
    (boost hf (by positivity)) (boost hff (by positivity))
  rw [hN 2 (by norm_num),hN 3 (by norm_num)]
  exact ⟨H2',H3⟩

end CriticalCollapse.RrChainD
