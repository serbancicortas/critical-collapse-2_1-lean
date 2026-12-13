module

public import CriticalCollapse.Proofs.RrChainC.StripRectangleIntegrals
public import CriticalCollapse.Proofs.RrChainC.StripA3NonlinearBounds

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e), mixed-lapse row):
the absolute integral of the actual lapse forcing on any outgoing
subinterval is bounded by its full-rectangle scalar product and the
uniform lapse power. Continuity supplies all integrability; the width
is absorbed only after the incoming integration. -/
theorem strip2B_A3LapseRectangle {T U W V a rho K C Λ : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hW : 0 ≤ W) (hV : V ∈ Icc (-W) 0)
    (ha : -1 < a) (hrho : 0 ≤ rho) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hwidth : W ≤ K*T^rho) {Ω f g : ℝ × ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) 0))
    (hbound : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) 0, |Ω p| ≤ C*|p.1|^a) :
    (∫ s in -U..-T, |∫ t in -W..V, Λ/2*Ω (s,t)-f (s,t)*g (s,t)|) ≤
      (|Λ|/2)*C*K/(a+1)*U^(rho+a+1) +
      (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)*g (s,t)|) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd : -W ≤ (0 : ℝ) := neg_nonpos.mpr hW
  let R := Icc (-U) (-T) ×ˢ Icc (-W) 0
  let F := fun p => Λ/2*Ω p-f p*g p
  let B := fun p => (|Λ|/2)*|Ω p|+|f p*g p|
  have hF : ContinuousOn F R := (hΩ.const_mul _).sub (hf.mul hg)
  have hB : ContinuousOn B R := (hΩ.abs.const_mul _).add (hf.mul hg).abs
  have hFV : ContinuousOn F (Icc (-U) (-T) ×ˢ Icc (-W) V) :=
    hF.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc le_rfl hV.2))
  have houter := intervalIntegral.integral_mono_on (μ := volume) hab
    (strip2B_outerIntervalIntegrable hab hV.1 hFV).1.abs
    (strip2B_outerIntervalIntegrable hab hcd hB).1 (fun s hs => by
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      have hbi : IntervalIntegrable (fun t => B (s,t)) volume (-W) 0 := (hB.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      calc
        _ ≤ ∫ t in -W..V, |F (s,t)| :=
          intervalIntegral.abs_integral_le_integral_abs hV.1
        _ ≤ ∫ t in -W..V, B (s,t) := by
          apply intervalIntegral.integral_mono_on hV.1
            ((hF.abs.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun t ht => hmap t ⟨ht.1,ht.2.trans hV.2⟩)).intervalIntegrable_of_Icc hV.1)
            ((hB.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun t ht => hmap t ⟨ht.1,ht.2.trans hV.2⟩)).intervalIntegrable_of_Icc hV.1)
          intro t _
          dsimp [F,B]
          simpa only [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            abs_sub (Λ/2*Ω (s,t)) (f (s,t)*g (s,t))
        _ ≤ ∫ t in -W..0, B (s,t) :=
          intervalIntegral.integral_mono_interval le_rfl hV.1 hV.2
            (ae_of_all _ (fun t => by dsimp [B]; positivity)) hbi)
  have hsplit : (∫ s in -U..-T, ∫ t in -W..0, B (s,t)) =
      (|Λ|/2)*(∫ s in -U..-T, ∫ t in -W..0, |Ω (s,t)|) +
      (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)*g (s,t)|) := by
    have hi : (∫ s in -U..-T, ∫ t in -W..0, B (s,t)) =
        ∫ s in -U..-T, ((|Λ|/2)*(∫ t in -W..0, |Ω (s,t)|) +
          (∫ t in -W..0, |f (s,t)*g (s,t)|)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      change (∫ t in -W..0, (|Λ|/2)*|Ω (s,t)|+|f (s,t)*g (s,t)|) = _
      have h1 : IntervalIntegrable (fun t => (|Λ|/2)*|Ω (s,t)|) volume (-W) 0 :=
        ((hΩ.abs.const_mul _).comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      have h2 : IntervalIntegrable (fun t => |f (s,t)*g (s,t)|) volume (-W) 0 :=
        ((hf.mul hg).abs.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul]
    rw [hi]
    have hOi : IntervalIntegrable (fun s => (|Λ|/2)*(∫ t in -W..0, |Ω (s,t)|)) volume (-U) (-T) :=
      (strip2B_outerIntervalIntegrable hab hcd hΩ.abs).1.const_mul _
    have hPi : IntervalIntegrable (fun s => ∫ t in -W..0, |f (s,t)*g (s,t)|) volume (-U) (-T) :=
      (strip2B_outerIntervalIntegrable hab hcd (hf.mul hg).abs).1
    rw [intervalIntegral.integral_add hOi hPi,intervalIntegral.integral_const_mul]
  have hpow : ContinuousOn (fun s : ℝ => C*|s|^a) (Icc (-U) (-T)) :=
    (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne).ne')).const_mul C
  have hΩI : (∫ s in -U..-T, ∫ t in -W..0, |Ω (s,t)|) ≤
      W*C/(a+1)*U^(a+1) := by
    have hp : (∫ s in -U..-T, ∫ t in -W..0, |Ω (s,t)|) ≤
        ∫ s in -U..-T, W*(C*|s|^a) := by
      apply intervalIntegral.integral_mono_on hab
        (strip2B_outerIntervalIntegrable hab hcd hΩ.abs).1
        ((hpow.const_mul W).intervalIntegrable_of_Icc hab)
      intro s hs
      have hmap : ∀ t ∈ Icc (-W) 0, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      have hi : IntervalIntegrable (fun t => |Ω (s,t)|) volume (-W) 0 :=
        (hΩ.abs.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      have hh := intervalIntegral.integral_mono_on hcd hi
        (intervalIntegrable_const (c := C*|s|^a)) (fun t ht => hbound (s,t) (hmap t ht))
      simpa only [intervalIntegral.integral_const,sub_neg_eq_add,zero_add,smul_eq_mul] using hh
    have hpI := strip2B_incomingMajorantIntegral hT hTU (by linarith : 0 < a+1) hC
      hpow (fun s hs => by rw [abs_of_nonneg (by positivity),show a+1-1=a by ring])
    simp only [abs_mul,abs_of_nonneg hC,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hpI
    calc
      _ ≤ W*(∫ s in -U..-T, C*|s|^a) := by
        simpa only [intervalIntegral.integral_const_mul] using hp
      _ ≤ W*(C/(a+1)*U^(a+1)) := mul_le_mul_of_nonneg_left hpI hW
      _ = _ := by ring
  have hwidthU : W ≤ K*U^rho :=
    hwidth.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU hrho) hK)
  have hpower : W*C/(a+1)*U^(a+1) ≤ C*K/(a+1)*U^(rho+a+1) := by
    calc
      _ ≤ (K*U^rho)*C/(a+1)*U^(a+1) := by
        have hU : 0 < U := hT.trans_le hTU
        have ha0 : 0 < a+1 := by linarith
        gcongr
      _ = C*K/(a+1)*(U^rho*U^(a+1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (hT.trans_le hTU)]
        congr 2
        ring
  rw [hsplit] at houter
  have hL := mul_le_mul_of_nonneg_left (hΩI.trans hpower)
    (show 0 ≤ |Λ|/2 by positivity)
  have hh := houter.trans (add_le_add hL (le_refl (∫ s in -U..-T, ∫ t in -W..0, |f (s,t)*g (s,t)|)))
  convert hh using 1
  ring

end CriticalCollapse.RrChainC
