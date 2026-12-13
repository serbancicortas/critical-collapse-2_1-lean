module

public import CriticalCollapse.Proofs.RrChainC.StripA3LapseRectangle

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e)): bound the mixed
lapse forcing using only the available rectangle, with the same
geometric power and the actual scalar product on that rectangle. -/
theorem strip2B_A3LapsePastRectangle {T U W V a rho K C Λ : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hV : V ∈ Icc (-W) 0)
    (ha : -1 < a) (hrho : 0 ≤ rho) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hwidth : W ≤ K*T^rho) {Ω f g : ℝ × ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hg : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hbound : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |Ω p| ≤ C*|p.1|^a) :
    (∫ s in -U..-T, |∫ t in -W..V, Λ/2*Ω (s,t)-f (s,t)*g (s,t)|) ≤
      (|Λ|/2)*C*K/(a+1)*U^(rho+a+1) +
      (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)*g (s,t)|) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  have hcd := hV.1
  have hlen : 0 ≤ V-(-W) := sub_nonneg.mpr hcd
  let R := Icc (-U) (-T) ×ˢ Icc (-W) V
  let F := fun p => Λ/2*Ω p-f p*g p
  let B := fun p => (|Λ|/2)*|Ω p|+|f p*g p|
  have hF : ContinuousOn F R := (hΩ.const_mul _).sub (hf.mul hg)
  have hB : ContinuousOn B R := (hΩ.abs.const_mul _).add (hf.mul hg).abs
  have houter := intervalIntegral.integral_mono_on (μ := volume) hab
    (strip2B_outerIntervalIntegrable hab hcd hF).1.abs
    (strip2B_outerIntervalIntegrable hab hcd hB).1 (fun s hs => by
      have hmap : MapsTo (fun t => (s,t)) (Icc (-W) V) R := fun t ht => ⟨hs,ht⟩
      calc
        _ ≤ ∫ t in -W..V, |F (s,t)| :=
          intervalIntegral.abs_integral_le_integral_abs hcd
        _ ≤ ∫ t in -W..V, B (s,t) := by
          apply intervalIntegral.integral_mono_on hcd
            ((hF.abs.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
            ((hB.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd)
          intro t _
          dsimp [F,B]
          simpa only [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
            abs_sub (Λ/2*Ω (s,t)) (f (s,t)*g (s,t)))
  have hsplit : (∫ s in -U..-T, ∫ t in -W..V, B (s,t)) =
      (|Λ|/2)*(∫ s in -U..-T, ∫ t in -W..V, |Ω (s,t)|) +
      (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)*g (s,t)|) := by
    have hi : (∫ s in -U..-T, ∫ t in -W..V, B (s,t)) =
        ∫ s in -U..-T, ((|Λ|/2)*(∫ t in -W..V, |Ω (s,t)|) +
          (∫ t in -W..V, |f (s,t)*g (s,t)|)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      have hmap : ∀ t ∈ Icc (-W) V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      change (∫ t in -W..V, (|Λ|/2)*|Ω (s,t)|+|f (s,t)*g (s,t)|) = _
      have h1 : IntervalIntegrable (fun t => (|Λ|/2)*|Ω (s,t)|) volume (-W) V :=
        ((hΩ.abs.const_mul _).comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      have h2 : IntervalIntegrable (fun t => |f (s,t)*g (s,t)|) volume (-W) V :=
        ((hf.mul hg).abs.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul]
    rw [hi]
    have hOi : IntervalIntegrable (fun s => (|Λ|/2)*(∫ t in -W..V, |Ω (s,t)|)) volume (-U) (-T) :=
      (strip2B_outerIntervalIntegrable hab hcd hΩ.abs).1.const_mul _
    have hPi : IntervalIntegrable (fun s => ∫ t in -W..V, |f (s,t)*g (s,t)|) volume (-U) (-T) :=
      (strip2B_outerIntervalIntegrable hab hcd (hf.mul hg).abs).1
    rw [intervalIntegral.integral_add hOi hPi,intervalIntegral.integral_const_mul]
  have hpow : ContinuousOn (fun s : ℝ => C*|s|^a) (Icc (-U) (-T)) :=
    (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne).ne')).const_mul C
  have hΩI : (∫ s in -U..-T, ∫ t in -W..V, |Ω (s,t)|) ≤
      W*C/(a+1)*U^(a+1) := by
    have hp : (∫ s in -U..-T, ∫ t in -W..V, |Ω (s,t)|) ≤
        ∫ s in -U..-T, (V-(-W))*(C*|s|^a) := by
      apply intervalIntegral.integral_mono_on hab
        (strip2B_outerIntervalIntegrable hab hcd hΩ.abs).1
        ((hpow.const_mul (V-(-W))).intervalIntegrable_of_Icc hab)
      intro s hs
      have hmap : ∀ t ∈ Icc (-W) V, (s,t) ∈ R := fun t ht => ⟨hs,ht⟩
      have hi : IntervalIntegrable (fun t => |Ω (s,t)|) volume (-W) V :=
        (hΩ.abs.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hcd
      have hh := intervalIntegral.integral_mono_on hcd hi
        (intervalIntegrable_const (c := C*|s|^a)) (fun t ht => hbound (s,t) (hmap t ht))
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
    have hpI := strip2B_incomingMajorantIntegral hT hTU (by linarith : 0 < a+1) hC
      hpow (fun s hs => by rw [abs_of_nonneg (by positivity),show a+1-1=a by ring])
    simp only [abs_mul,abs_of_nonneg hC,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hpI
    calc
      _ ≤ (V-(-W))*(∫ s in -U..-T, C*|s|^a) := by
        simpa only [intervalIntegral.integral_const_mul] using hp
      _ ≤ (V-(-W))*(C/(a+1)*U^(a+1)) := mul_le_mul_of_nonneg_left hpI hlen
      _ ≤ W*(C/(a+1)*U^(a+1)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hV.2])
          (mul_nonneg (div_nonneg hC (by linarith)) (Real.rpow_nonneg (hT.trans_le hTU).le _))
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
  have hh := houter.trans (add_le_add hL (le_refl (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)*g (s,t)|)))
  convert hh using 1
  ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the four
nonlinear and mixed-lapse forcing bounds on a closed characteristic
rectangle, with no continuation beyond its upper V endpoint. -/
theorem strip2B_A3PastForcingIntegral {T U W V a rho z K C Ck C0 M Λ : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hV : V ∈ Icc (-W) 0)
    (ha : -1 < a) (hrho : 0 < rho) (hz : 0 < z)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hCk : 0 ≤ Ck) (hC0 : 0 ≤ C0)
    (hwidth : W ≤ K*T^rho)
    {k kN e eN gamma gammaN radius radiusN : ℝ → ℝ}
    {Ω f g : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (Icc (-U) (-T)))
    (hkN : ContinuousOn kN (Icc (-U) (-T)))
    (he : ContinuousOn e (Icc (-U) (-T)))
    (heN : ContinuousOn eN (Icc (-U) (-T)))
    (hg : ContinuousOn gamma (Icc (-U) (-T)))
    (hgN : ContinuousOn gammaN (Icc (-U) (-T)))
    (hr : ContinuousOn radius (Icc (-U) (-T)))
    (hrN : ContinuousOn radiusN (Icc (-U) (-T)))
    (hΩ : ContinuousOn Ω (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hf : ContinuousOn f (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hgv : ContinuousOn g (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hkp : ∀ s ∈ Icc (-U) (-T), 0 ≤ k s ∧ k s ≤ Ck/|s|)
    (hkNp : ∀ s ∈ Icc (-U) (-T), 0 ≤ kN s ∧ kN s ≤ Ck/|s|)
    (hdatum : ∀ s ∈ Icc (-U) (-T), |eN s| ≤ C0*|s|^rho)
    (heb : ∀ s ∈ Icc (-U) (-T), |e s| ≤ 1 ∧ |e s| ≤ M*|s|^z)
    (heNb : ∀ s ∈ Icc (-U) (-T), |eN s| ≤ 1 ∧ |eN s| ≤ M*|s|^z)
    (hgp : ∀ s ∈ Icc (-U) (-T), 0 ≤ gamma s ∧ gamma s ≤ C*|s|^(-2 : ℝ))
    (hgNp : ∀ s ∈ Icc (-U) (-T), 0 ≤ gammaN s ∧ gammaN s ≤ C*|s|^(-2 : ℝ))
    (hR : ∀ s ∈ Icc (-U) (-T), |radius s-|s|/2| ≤ C*|s|^(a+2))
    (hRN : ∀ s ∈ Icc (-U) (-T), |radiusN s-|s|/2| ≤ C*|s|^(a+2))
    (hΩb : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, |Ω p| ≤ C*|p.1|^a) :
    (∫ s in -U..-T,
      |(k s-kN s)*eN s +
        (|Λ|/2)*(gamma s*(radius s-|s|/2)-gammaN s*(radiusN s-|s|/2)) +
        (k s*(Real.exp (e s)-1-e s)-kN s*(Real.exp (eN s)-1-eN s)) +
        (∫ t in -W..V, Λ/2*Ω (s,t)-f (s,t)*g (s,t))|) ≤
      Ck*C0/rho*U^rho + |Λ| *C^2/(a+1)*U^(a+1) +
      Ck*M^2/z*U^(2*z) + (|Λ|/2)*C*K/(a+1)*U^(rho+a+1) +
      (∫ s in -U..-T, ∫ t in -W..V, |f (s,t)*g (s,t)|) := by
  have hab : -U ≤ -T := neg_le_neg hTU
  let D := fun s => (k s-kN s)*eN s
  let R := fun s => (|Λ|/2)*(gamma s*(radius s-|s|/2)-gammaN s*(radiusN s-|s|/2))
  let Q := fun s => k s*(Real.exp (e s)-1-e s)-kN s*(Real.exp (eN s)-1-eN s)
  let I := fun s => ∫ t in -W..V, Λ/2*Ω (s,t)-f (s,t)*g (s,t)
  have hDc : ContinuousOn D (Icc (-U) (-T)) := (hk.sub hkN).mul heN
  have hRc : ContinuousOn R (Icc (-U) (-T)) :=
    ((hg.mul (hr.sub (continuous_abs.continuousOn.div_const 2))).sub
      (hgN.mul (hrN.sub (continuous_abs.continuousOn.div_const 2)))).const_mul _
  have hQc : ContinuousOn Q (Icc (-U) (-T)) :=
    (hk.mul (((Real.continuous_exp.comp_continuousOn he).sub continuousOn_const).sub he)).sub
      (hkN.mul (((Real.continuous_exp.comp_continuousOn heN).sub continuousOn_const).sub heN))
  have hIc : IntervalIntegrable I volume (-U) (-T) :=
    (strip2B_outerIntervalIntegrable hab hV.1 ((hΩ.const_mul _).sub (hf.mul hgv))).1
  have hDi := hDc.intervalIntegrable_of_Icc (μ := volume) hab
  have hRi := hRc.intervalIntegrable_of_Icc (μ := volume) hab
  have hQi := hQc.intervalIntegrable_of_Icc (μ := volume) hab
  have hsum : (∫ s in -U..-T, |D s+R s+Q s+I s|) ≤
      (∫ s in -U..-T, |D s|)+(∫ s in -U..-T, |R s|)+
        (∫ s in -U..-T, |Q s|)+(∫ s in -U..-T, |I s|) := by
    have hh := intervalIntegral.integral_mono_on hab
      (((hDi.add hRi).add hQi).add hIc).abs
      (((hDi.abs.add hRi.abs).add hQi.abs).add hIc.abs) (fun s _ => by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
    simpa only [intervalIntegral.integral_add hDi.abs hRi.abs,
      intervalIntegral.integral_add (hDi.abs.add hRi.abs) hQi.abs,
      intervalIntegral.integral_add ((hDi.abs.add hRi.abs).add hQi.abs) hIc.abs] using hh
  have hD := strip2B_A3DatumIntegral hT hTU hrho hCk hC0 hk hkN heN hkp hkNp hdatum
  have hR0 := strip2B_A3RadiusIntegral hT hTU ha hC hg hgN hr hrN hgp hgNp hR hRN
  have hRbound : (∫ s in -U..-T, |R s|) ≤ |Λ| *C^2/(a+1)*U^(a+1) := by
    have heq : (∫ s in -U..-T, |R s|) = (|Λ|/2)*
        (∫ s in -U..-T, |gamma s*(radius s-|s|/2)-gammaN s*(radiusN s-|s|/2)|) := by
      simp only [R,abs_mul,abs_of_nonneg (show 0 ≤ |Λ|/2 by positivity),
        intervalIntegral.integral_const_mul]
    rw [heq]
    convert mul_le_mul_of_nonneg_left hR0 (show 0 ≤ |Λ|/2 by positivity) using 1
    ring
  have hQ := strip2B_A3QuadraticIntegral hT hTU hz hCk hk hkN he heN hkp hkNp heb heNb
  have hI := strip2B_A3LapsePastRectangle (Λ := Λ) hT hTU hV ha hrho.le hK hC hwidth hΩ hf hgv hΩb
  exact hsum.trans (by
    change (∫ s in -U..-T, |D s|)+(∫ s in -U..-T, |R s|)+
      (∫ s in -U..-T, |Q s|)+(∫ s in -U..-T, |I s|) ≤ _
    have hh := add_le_add (add_le_add (add_le_add hD hRbound) hQ) hI
    convert hh using 1
    ring)

end CriticalCollapse.RrChainC
