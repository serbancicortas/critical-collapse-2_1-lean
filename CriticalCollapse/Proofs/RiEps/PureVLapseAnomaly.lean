module

public import CriticalCollapse.Proofs.RiEps.RegisteredCone
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Ri211 Elem RrChainA GammaCe Rrx294

/-- RIE-HU, pure outgoing completion: the third signed trace anomaly
is the third within-domain logarithmic derivative from RIE-A3. -/
theorem thirdLapseAnomaly_trace {D : Set (ℝ × ℝ)} {a b eps : ℝ}
    {r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hab : a < b) (hcone : ∀ v ∈ Icc a b, (a,v) ∈ D)
    {v : ℝ} (hv : v ∈ Icc a b) (hp : partialV D r (a,v) ≠ 0) :
    derivWithin (fun w => eps*(2-eps)*
      (partialV D (partialV D (partialV D r)) (a,w)/partialV D r (a,w)-
        (partialV D (partialV D r) (a,w)/partialV D r (a,w))^2)) (Icc a b) v =
      eps*(2-eps)*partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) (a,v) := by
  let P := partialV D r
  let Q := partialV D P
  let R := partialV D Q
  have hP : ContDiffOn ℝ 3 P D := contDiffOn_partialV hr hD
  have hQ : ContDiffOn ℝ 2 Q D := contDiffOn_partialV hP hD
  have hR : ContDiffOn ℝ 1 R D := contDiffOn_partialV hQ hD
  have hdP := GammaCe.trace_hasDerivWithinAt hcone
    (hP.differentiableOn (by norm_num) _ (hcone v hv))
  have hdQ := GammaCe.trace_hasDerivWithinAt hcone
    (hQ.differentiableOn (by norm_num) _ (hcone v hv))
  have hdR := GammaCe.trace_hasDerivWithinAt hcone
    (hR.differentiableOn (by norm_num) _ (hcone v hv))
  have hCalc := ((hdR.div hdP hp).sub ((hdQ.div hdP hp).pow 2)).const_mul (eps*(2-eps))
  have hDeriv := hCalc.derivWithin (uniqueDiffOn_Icc hab v hv)
  simp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hDeriv
  change derivWithin (fun w => eps*(2-eps)*(R (a,w)/P (a,w)-(Q (a,w)/P (a,w))^2))
    (Icc a b) v = _
  rw [hDeriv,
    partialV_log_third_local hD hP (hcone v hv) hp]
  dsimp only [P, Q, R]
  field_simp [hp]
  ring

/-- RIE-HU, pure outgoing completion: the registered RIE-A3 bound
controls the exact third anomaly on the closed characteristic trace. -/
theorem thirdLapseAnomaly_registered {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ e > 0, ∃ UF ∈ Ioo (0:ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn < 0, ∀ eps ∈ Ioc (0:ℝ) (min e (1/(1+Real.logb 2 (1/UF)))),
      let a := uEps eps
      let b := vCurveEps c L eps a
      ∀ T : NonCollapsingSolutionData a b eps L,
      T.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
      uIn ≤ a →
      ∀ v ∈ Icc a b,
        |derivWithin (fun w => eps*(2-eps)*
          (partialV T.domain (partialV T.domain (partialV T.domain T.radius)) (a,w)/
              partialV T.domain T.radius (a,w)-
            (partialV T.domain (partialV T.domain T.radius) (a,w)/
              partialV T.domain T.radius (a,w))^2)) (Icc a b) v| ≤
          C*eps*|v|^(-3 : ℝ) := by
  obtain ⟨e,he,UF,hUF,C,hC,H⟩ := rieA3_registered_onRegionIEps n hn L hL
  refine ⟨e,he,UF,hUF,C,hC,?_⟩
  intro c hc uIn hu eps heps a b T hT hdata hua v hv
  obtain ⟨hc0,_⟩ := rrP_sourceParameterBounds hn hc
  have hD : T.domain = regionI c L uIn := by
    rw [hT,Ria279.regionI_eq_regionK (by linarith only [hc0] : 0 < c^2)]
    simp [curveCoeffEps,zEps,cEps,zC]
  have hSol : IsDoubleNullSolution 2 L (regionI c L uIn) T.OmegaSq T.radius T.phi :=
    hD ▸ LocRi191.gtContU_solution_two T.solution
  have hb : (a,v) ∈ regionIEps uIn a c L eps := ⟨hua,le_rfl,hv.1,hv.2⟩
  rw [thirdLapseAnomaly_trace T.solution.2.1 T.solution.2.2.2.1 T.hab T.cone hv
    (T.dRadius_pos v hv).ne']
  have hcoeff : 0 ≤ eps*(2-eps) := by
    have hh := heps.2.trans (min_le_right _ _)
    have hlog : 0 ≤ Real.logb 2 (1/UF) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hUF.1).2 hUF.2.le)
    have he1 := hh.trans ((div_le_one (by positivity : 0 < 1+Real.logb 2 (1/UF))).2
      (by linarith only [hlog]))
    exact mul_nonneg heps.1.le (by linarith only [he1])
  rw [abs_mul,abs_of_nonneg hcoeff,hD]
  exact (H c hc uIn hu T.OmegaSq T.radius T.phi hSol (hD ▸ hdata)
    (hD ▸ T.solution.2.2.2.1) eps heps v hb).2

end CriticalCollapse.RiEps
