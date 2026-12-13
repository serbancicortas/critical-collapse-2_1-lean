module

public import CriticalCollapse.Proofs.RrChainA.AnomalyPositive
public import CriticalCollapse.Proofs.RrChainA.AnomalyIntegral
public import CriticalCollapse.Proofs.RrChainA.AnomalyUpper

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull NCData Rrx294 GammaCe

/-- Graph node R63B-4, A0 (RR-63B-STEPS L225–228): on the prescribed
solution/data cone, the unsigned first-anomaly integral is exactly H_epsilon,
is nonnegative, and has the H0 uniform bound. Positivity is derived from
the actual background wave equation, rather than assumed of the anomaly. -/
theorem r63b4_absoluteSeamIntegral {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn a b eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      0 ≤ eps → eps ≤ 1 → ∀ D : NonCollapsingSolutionData a b eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ v ∈ Icc a b,
      (∫ w in a..v, |eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,w)/partialV D.domain D.radius (a,w))|) =
        eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) ∧
      0 ≤ eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) ∧
      eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) ≤
        C*eps*|a|^(2-c^2*(c^2+1)) := by
  obtain ⟨UP,hUP,hUP1,HP⟩ := rrF1H_backgroundRadiusNonneg hn hΛ
  obtain ⟨C,hC,UB,hUB,_hUB1,HB⟩ := rrF1H_upperBounds hn hΛ
  refine ⟨C,hC,min UP UB,lt_min hUP hUB,(min_le_left _ _).trans hUP1,?_⟩
  intro c uIn a b eps hc huIn hcut he0 he1 D hdom hdata v hv
  have hs : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hs' := hs
  have hd' := hdata
  rw [hdom] at hs' hd'
  have Hpos := HP c uIn hc huIn (hcut.trans (min_le_left _ _)) D.OmegaSq D.radius D.phi hs' hd'
  have hcoeff : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith only [he1])
  have hsign (w : ℝ) (hw : w ∈ Icc a b) :
      0 ≤ eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,w)/partialV D.domain D.radius (a,w)) := by
    have hp := D.cone w hw
    have hr2 : 0 ≤ partialV D.domain (partialV D.domain D.radius) (a,w) := by
      rw [hdom] at hp ⊢
      exact Hpos _ hp
    exact mul_nonneg hcoeff (div_nonneg hr2 (D.dRadius_pos w hw).le)
  have hident : (∫ w in a..v, |eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w)/partialV D.domain D.radius (a,w))|) =
      ∫ w in a..v, eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,w)/partialV D.domain D.radius (a,w)) := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le hv.1] at hw
    exact abs_of_nonneg (hsign w ⟨hw.1,hw.2.trans hv.2⟩)
  have hprim := r63b4_signedSeamIntegral D hv
  have hnon : 0 ≤ ∫ w in a..v, eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w)/partialV D.domain D.radius (a,w)) :=
    intervalIntegral.integral_nonneg hv.1 (fun w hw => hsign w ⟨hw.1,hw.2.trans hv.2⟩)
  have hp := D.cone v hv
  rw [hdom] at hp
  have hup := (HB c uIn hc huIn (hcut.trans (min_le_right _ _)) D.OmegaSq D.radius D.phi
    hs' hd' eps ⟨he0,he1⟩ (a,v) hp).1
  rw [← hdom] at hup
  exact ⟨hident.trans hprim,hprim ▸ hnon,(le_abs_self _).trans hup⟩

end CriticalCollapse.RrChainA
