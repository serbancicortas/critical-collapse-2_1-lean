module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology GammaCe

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L24–26):
a zero-valued anomaly with zero right derivative extends by zero with an
ordinary derivative equal to zero at the seam. The one-sided derivative
uses the original closed source interval. -/
theorem rrF1H_zeroExtensionDerivative {a b : ℝ} {H : ℝ → ℝ}
    (hab : a < b) (hH : H a = 0)
    (hd : HasDerivWithinAt H 0 (Icc a b) a) :
    HasDerivAt (fun v => if a < v then H v else 0) 0 a := by
  let F := fun v => if a < v then H v else 0
  have hl : HasDerivWithinAt F 0 (Iic a) a := by
    apply (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr_of_mem
    · intro v hv
      simp only [F,ite_eq_right (not_lt.mpr hv)]
    · exact le_rfl
  have hr : HasDerivWithinAt F 0 (Icc a b) a := by
    apply hd.congr_of_mem
    · intro v hv
      dsimp only [F]
      by_cases hlt : a < v
      · simp only [ite_eq_left hlt]
      · have he : v = a := le_antisymm (not_lt.mp hlt) hv.1
        simp only [he,lt_self_iff_false,ite_false,hH]
    · exact ⟨le_rfl,hab.le⟩
  have hdF := hl.union hr
  rw [Iic_union_Icc_eq_Iic hab.le] at hdF
  exact hdF.hasDerivAt (Iic_mem_nhds hab)

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L24–26):
zero extension of a continuous right trace with zero endpoint value is
continuous at the seam, using only its closed-interval continuity. -/
theorem rrF1H_zeroExtensionContinuous {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : h a = 0) (hc : ContinuousWithinAt h (Icc a b) a) :
    ContinuousAt (fun v => if a < v then h v else 0) a := by
  have hl : ContinuousWithinAt (fun v => if a < v then h v else 0) (Iic a) a := by
    apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_mem
    · intro v hv
      simp only [ite_eq_right (not_lt.mpr hv)]
    · exact le_rfl
  have hr : ContinuousWithinAt (fun v => if a < v then h v else 0) (Icc a b) a := by
    apply hc.congr_of_mem
    · intro v hv
      by_cases hlt : a < v
      · simp only [ite_eq_left hlt]
      · have he : v = a := le_antisymm (not_lt.mp hlt) hv.1
        simp only [he,lt_self_iff_false,ite_false,hh]
    · exact ⟨le_rfl,hab.le⟩
  have hu := hl.union hr
  rw [Iic_union_Icc_eq_Iic hab.le] at hu
  exact hu.continuousAt (Iic_mem_nhds hab)

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L24–26):
the actual background anomaly extended by zero has derivative zero at the
vertex, and its first signed derivative extends continuously. Both endpoint
jets follow from the centre equations and source data, rather than premises
about an anomaly or a lapse jet. This is a prescribed-data intermediate. -/
theorem rrF1H_prescribedSeamRegularity {Λ c K uIn a b eps : ℝ}
    (hΛ : Λ < 0) (hK : 0 < K) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    (D : NonCollapsingSolutionData a b eps Λ)
    (hdom : D.domain = Ri211.regionK (c^2) K uIn)
    (hdata : HasCenterData D.domain (phiCenterLog c)
      D.OmegaSq D.radius D.phi) :
    let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
    let h1 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
    HasDerivAt (fun v => if a < v then H v else 0) 0 a ∧
    ContinuousAt (fun v => if a < v then h1 v else 0) a := by
  intro H h1
  have hs : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have ht := D.cone a ⟨le_rfl,D.hab.le⟩
  have hs' := hs
  have hd' := hdata
  rw [hdom] at hs' hd' ht
  have hc := (rrF1H_centerAnomalies hΛ hK huIn hP1 hs' hd' ht eps).1
  rw [← hdom] at hc
  have hH : H a = 0 := Rrx294.r63b1_anomalyVertex eps D.dRadius_vertex
  have hh : h1 a = 0 := hc
  have hd := rrF1H_firstDerivative D (v := a) ⟨le_rfl,D.hab.le⟩
  change HasDerivWithinAt H (h1 a) (Icc a b) a at hd
  rw [hh] at hd
  exact ⟨rrF1H_zeroExtensionDerivative D.hab hH hd,
    rrF1H_zeroExtensionContinuous D.hab hh
      (rrF1H_secondDerivative D (v := a) ⟨le_rfl,D.hab.le⟩).continuousWithinAt⟩

/-- Graph node RR-F1-L1, seam correction R4 (live graph NOTE;
RR-F1-DOWNSTREAM L50–58): subtracting a right anomaly from a continuous
physical jet creates the exact signed jump. This is a calculus implication;
its physical-jet continuity is instantiated from the solution separately. -/
theorem rrF1L1_secondJetJump {a delta : ℝ} {f h : ℝ → ℝ}
    (hf : ContinuousAt f a) (hh : Tendsto h (𝓝[>] a) (𝓝 delta)) :
    Tendsto (fun v => f v - if a < v then h v else 0) (𝓝[<] a) (𝓝 (f a)) ∧
    Tendsto (fun v => f v - if a < v then h v else 0) (𝓝[>] a) (𝓝 (f a-delta)) := by
  constructor
  · apply (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [ite_eq_right (not_lt.mpr hv.le),sub_zero]
  · apply ((hf.tendsto.mono_left nhdsWithin_le_nhds).sub hh).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : a < v := hv
    simp only [ite_eq_left hv']

/-- Graph node RR-F1-L1, seam correction R4 (live graph NOTE):
the renormalized second jet is discontinuous whenever the stated jump is
nonzero. In particular, physical continuity cannot be used to assert
continuity after subtracting h2 times the strict outgoing indicator. -/
theorem rrF1L1_secondJetNotContinuous {a delta : ℝ} {f h : ℝ → ℝ}
    (hf : ContinuousAt f a) (hh : Tendsto h (𝓝[>] a) (𝓝 delta)) (hd : delta ≠ 0) :
    ¬ ContinuousAt (fun v => f v - if a < v then h v else 0) a := by
  intro hc
  have hright := (rrF1L1_secondJetJump hf hh).2
  have he := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hright
  simp only [lt_self_iff_false,ite_false,sub_zero] at he
  exact hd (by linarith only [he])

/-- Graph node RR-F1-H, H-Gamma (RR-F1-DOWNSTREAM L24–26):
the corner's actual second background tilde-lapse jet and the signed
anomaly match the epsilon centre value exactly. The identity retains
both the Garfinkle subtraction and the Lambda/2 shift. -/
theorem rrF1H_secondJetCornerMatching (eps Λ : ℝ) :
    (1-eps)^2*(|Λ|/2) + eps*(2-eps)*|Λ|/2 = |Λ|/2 ∧
    (1-eps)^2*(-Λ/2) + eps*(2-eps)*(-Λ)/2 + Λ/2 = 0 := by
  constructor <;> ring

end CriticalCollapse.RrChainA
