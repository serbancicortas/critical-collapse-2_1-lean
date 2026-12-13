module

public import CriticalCollapse.Proofs.GarfProv.Triangle
public import CriticalCollapse.Proofs.GarfR.Radius

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set MeasureTheory GarfExact DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L148-L178, reviewed Gamma correction): a nonnegative divergence
with zero centre flux forces the outgoing component to vanish. Every derivative
is within D0; only C1 fluxes and continuity on compact triangles are used. -/
theorem outgoing_zero_of_energy {P Q : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 1 P D0) (hQ : ContDiffOn ℝ 1 Q D0)
    (hPc : ∀ t : ℝ, t < 0 → P (t,t) = 0)
    (hQc : ∀ t : ℝ, t < 0 → Q (t,t) = 0)
    (hdiv : ∀ p ∈ D0,
      partialV D0 (fun q => Q q ^ 2) p ≤ partialU D0 (fun q => P q ^ 2) p) :
    EqOn P (fun _ => 0) D0 := by
  intro p hp
  by_cases he : p.1 = p.2
  · have ep : p = (p.2,p.2) := Prod.ext he rfl
    rw [ep]
    exact hPc p.2 hp.2
  have hab : p.1 < p.2 := lt_of_le_of_ne hp.1 he
  let a := p.1
  let b := p.2
  let A := partialU D0 (fun q => P q ^ 2)
  let B := partialV D0 (fun q => Q q ^ 2)
  let T : Set (ℝ × ℝ) := {q | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b}
  have hsub : T ⊆ D0 := fun q hq => ⟨hq.2.1, hq.2.2.trans_lt hp.2⟩
  have hAc : ContinuousOn A T :=
    ((contDiffOn_partialU (n := 0) (by simpa using hP.pow 2) garfExact_uniqueDiff).continuousOn).mono hsub
  have hBc : ContinuousOn B T :=
    ((contDiffOn_partialV (n := 0) (by simpa using hQ.pow 2) garfExact_uniqueDiff).continuousOn).mono hsub
  have hmono : (∫ u in a..b, ∫ v in u..b, B (u,v)) ≤
      ∫ u in a..b, ∫ v in u..b, A (u,v) := by
    apply intervalIntegral.integral_mono_on hab.le
      ((triangle_primitives_continuous hBc).1.intervalIntegrable_of_Icc hab.le)
      ((triangle_primitives_continuous hAc).1.intervalIntegrable_of_Icc hab.le)
    intro u hu
    have hm : MapsTo (fun v => (u,v)) (Icc u b) T := fun v hv => ⟨hu.1, hv.1, hv.2⟩
    apply intervalIntegral.integral_mono_on hu.2
      ((hBc.comp (by fun_prop) hm).intervalIntegrable_of_Icc hu.2)
      ((hAc.comp (by fun_prop) hm).intervalIntegrable_of_Icc hu.2)
    intro v hv
    exact hdiv (u,v) (hsub (hm hv))
  rw [triangle_swap hab.le hAc] at hmono
  have hAI : (∫ v in a..b, ∫ u in a..v, A (u,v)) =
      -(∫ v in a..b, P (a,v)^2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hab.le] at hv
    have hm : ∀ u ∈ uIcc a v, (u,v) ∈ D0 := by
      intro u hu
      rw [uIcc_of_le hv.1] at hu
      exact ⟨hu.2, hv.2.trans_lt hp.2⟩
    have hi := Energy2.integral_partialU_segment garfExact_uniqueDiff (hP.pow 2) hm
    dsimp only [A]
    rw [hi, hPc v (hv.2.trans_lt hp.2), zero_pow (by decide : 2 ≠ 0), zero_sub]
  have hBI : (∫ u in a..b, ∫ v in u..b, B (u,v)) = ∫ u in a..b, Q (u,b)^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab.le] at hu
    have hm : ∀ v ∈ uIcc u b, (u,v) ∈ D0 := by
      intro v hv
      rw [uIcc_of_le hu.2] at hv
      exact ⟨hv.1, hv.2.trans_lt hp.2⟩
    have hi := Energy2.integral_partialV_segment garfExact_uniqueDiff (hQ.pow 2) hm
    dsimp only [B]
    rw [hi, hQc u (hu.2.trans_lt hp.2), zero_pow (by decide : 2 ≠ 0), sub_zero]
  rw [hAI, hBI] at hmono
  have hposP : 0 ≤ ∫ v in a..b, P (a,v)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hposQ : 0 ≤ ∫ u in a..b, Q (u,b)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hz : (∫ v in a..b, P (a,v)^2) = 0 := by linarith
  have hm : MapsTo (fun v => (a,v)) (Icc a b) D0 :=
    fun v hv => ⟨hv.1, hv.2.trans_lt hp.2⟩
  have hc : ContinuousOn (fun v => P (a,v)^2) (Icc a b) :=
    (hP.continuousOn.comp (by fun_prop) hm).pow 2
  have hPb : P (a,b)^2 = 0 := by
    by_contra hn
    have hi := intervalIntegral.integral_pos hab hc
      (fun _ _ => sq_nonneg _) ⟨b, ⟨hab.le, le_rfl⟩, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)⟩
    linarith
  exact sq_eq_zero_iff.mp hPb

end CriticalCollapse.GarfProv
