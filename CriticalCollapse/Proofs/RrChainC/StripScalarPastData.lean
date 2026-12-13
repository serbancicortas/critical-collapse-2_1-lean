module

public import CriticalCollapse.Proofs.RrChainC.StripScalarPastEquation

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.2): the first outgoing
scalar datum controls its variation up to the end of the available
characteristic rectangle, with the full source width in the coefficient. -/
theorem strip2B_outgoingPastAmplitude {T U W V a q rho K C : ℝ}
    (hV0 : V ∈ Icc (-W) 0) (hT : 0 < T) (hTU : T ≤ U) (hT1 : T ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hrho : 0 ≤ rho) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hdata : ∀ v ∈ Icc (-W) V,
      |partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (-T,v)| ≤
        C*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) :
    ∀ v ∈ Icc (-W) V, |φ (-T,v)-φ (-T,-W)| ≤ C*(K+K^(q+1)) := by
  let D := Icc (-U) (-T) ×ˢ Icc (-W) V
  have htrace : ∀ v ∈ Icc (-W) V, HasDerivWithinAt (fun t => φ (-T,t))
      (partialV D φ (-T,v)) (Icc (-W) V) v := by
    intro v hv
    exact GammaCe.trace_hasDerivWithinAt
      (fun t ht => show (-T,t) ∈ D from ⟨⟨neg_le_neg hTU,le_rfl⟩,ht⟩)
      ((hφ (-T,v) ⟨⟨neg_le_neg hTU,le_rfl⟩,hv⟩).differentiableWithinAt (by norm_num))
  have hsup : ∀ v ∈ Ico (-W) V, ‖partialV D φ (-T,v)‖ ≤
      C*(T^(a+1)+W^q*T^(-(1/2 : ℝ))) := by
    intro v hv
    have hVW : |v| ≤ W := by rw [abs_of_neg (hv.2.trans_le hV0.2)]; linarith [hv.1]
    have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg v) hVW hq) (Real.rpow_nonneg hT.le (-(1/2 : ℝ)))
    have hb : ‖partialV D φ (-T,v)‖ ≤ C*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ))) := by
      simpa only [Real.norm_eq_abs] using hdata v ⟨hv.1,hv.2.le⟩
    exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) hC)
  have hlead : W*T^(a+1) ≤ K := by
    calc
      _ ≤ (K*T^rho)*T^(a+1) := mul_le_mul_of_nonneg_right hwidth (by positivity)
      _ = K*T^(rho+(a+1)) := by rw [mul_assoc,← Real.rpow_add hT]
      _ ≤ K*1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hT.le hT1 (by linarith)) hK
      _ = K := mul_one _
  have htail : W^(q+1)*T^(-(1/2 : ℝ)) ≤ K^(q+1) := by
    calc
      _ ≤ (K*T^rho)^(q+1)*T^(-(1/2 : ℝ)) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hW.le hwidth (by linarith)) (by positivity)
      _ = K^(q+1)*T^((a+1)/2) := by
        rw [Real.mul_rpow hK (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le]
        calc
          _ = K^(q+1)*(T^(rho*(q+1))*T^(-(1/2 : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add hT,hbalance]; congr 2; ring
      _ ≤ K^(q+1)*1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hT.le hT1 (by linarith)) (by positivity)
      _ = _ := mul_one _
  intro v hv
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' htrace hsup v hv
  simp only [Real.norm_eq_abs,sub_neg_eq_add] at hm
  have hlength : v+W ≤ W := by linarith [hv.2,hV0.2]
  have hb := hm.trans (mul_le_mul_of_nonneg_left hlength
    (show 0 ≤ C*(T^(a+1)+W^q*T^(-(1/2 : ℝ))) by positivity))
  have he : C*(T^(a+1)+W^q*T^(-(1/2 : ℝ)))*W =
      C*(W*T^(a+1)+W^(q+1)*T^(-(1/2 : ℝ))) := by
    have hp : W*W^q = W^(q+1) := by
      conv_lhs => lhs; rw [← Real.rpow_one W]
      rw [← Real.rpow_add hW]
      congr 1
      ring
    calc
      _ = C*(W*T^(a+1)+(W*W^q)*T^(-(1/2 : ℝ))) := by ring
      _ = _ := by rw [hp]
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hlead htail) hC)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.2): on the actual local
rectangle, the approximate scalar derivatives obey the two bounds
used in A1–A3. The retained outgoing power depends on the terminal
scale. The incoming estimate uses only the tangential scalar datum. -/
theorem strip2B_approximateScalarPastBounds {T U W V a q rho K CI CO : ℝ}
    (hV : V ∈ Icc (-W) 0) (hV' : -W < V) (hT : 0 < T) (hTU : T < U)
    (hT1 : T ≤ 1) (hW : 0 < W) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hrho : 0 ≤ rho) (hK : 0 ≤ K) (hCO : 0 ≤ CO)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho) :
    let Q := Icc (-U) (-T) ×ˢ Icc (-W) V
    ∀ {φ : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 2 φ Q →
      (∀ s ∈ Icc (-U) (-T), |partialU Q φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
      (∀ v ∈ Icc (-W) V, |partialV Q φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
      ∀ p ∈ Q,
        |partialU Q (stripPhiA (-T) (-W) φ) p| ≤ (CI+CO*(K+K^(q+1))/2)*|p.1|^(-1 : ℝ) ∧
        |partialV Q (stripPhiA (-T) (-W) φ) p| ≤
          CO*|p.1|^(-(1/2 : ℝ))*(T^(a+3/2)+|p.2|^q) := by
  intro Q φ hφ hN hOut p hp
  have ht := neg_neg_of_pos hT
  have hu := neg_lt_neg hTU
  obtain ⟨haReg,hpart⟩ := strip2B_approximateScalarPast hu ht hV' hφ
  have hamp := strip2B_outgoingPastAmplitude hV hT hTU.le hT1 hW ha hq hrho hK hCO
    hbalance hwidth (hφ.of_le (by norm_num)) hOut p.2 hp.2
  have hp0 := hp.1.2.trans_lt ht
  have hU := abs_pos.mpr hp0.ne
  have hTle : T ≤ |p.1| := by rw [abs_of_neg hp0]; linarith only [hp.1.2]
  have hroot : Real.sqrt (T/|p.1|) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hU).mpr hTle)
  have hline : HasDerivWithinAt (fun s : ℝ => (s,p.2)) (1,0) (Icc (-U) (-T)) p.1 :=
    (hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2)
  have he := ((haReg p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt p.1 hline (fun s hs => show (s,p.2) ∈ Q from ⟨hs,hp.2⟩)
  have hin := ((hφ (p.1,-W) ⟨hp.1,⟨le_rfl,hV.1⟩⟩).differentiableWithinAt (by norm_num))
    |>.hasFDerivWithinAt
    |>.comp_hasDerivWithinAt p.1
      ((hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ (-W)))
      (fun s hs => show (s,-W) ∈ Q from ⟨hs,⟨le_rfl,hV.1⟩⟩)
  change HasDerivWithinAt (fun s => φ (s,-W)) (partialU Q φ (p.1,-W)) (Icc (-U) (-T)) p.1 at hin
  have hfac := (approximateSolutionStrip_sqrtFactor (abs_pos.mpr ht.ne) hp0).mono
    (show Icc (-U) (-T) ⊆ Iio (0 : ℝ) from fun _ hs => hs.2.trans_lt ht)
  have hdu := (uniqueDiffOn_Icc hu p.1 hp.1).eq_deriv _ he
    (hin.add (hfac.mul_const (φ (-T,p.2)-φ (-T,-W))))
  change partialU Q (stripPhiA (-T) (-W) φ) p =
    partialU Q φ (p.1,-W) +
      Real.sqrt (|-T|/|p.1|)/(2*|p.1|)*(φ (-T,p.2)-φ (-T,-W)) at hdu
  simp only [abs_neg,abs_of_pos hT] at hdu
  constructor
  · rw [hdu]
    calc
      _ ≤ |partialU Q φ (p.1,-W)| +
        (Real.sqrt (T/|p.1|)/(2*|p.1|))*|φ (-T,p.2)-φ (-T,-W)| := by
          have hfac0 : 0 ≤ Real.sqrt (T/|p.1|)/(2*|p.1|) := by positivity
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hfac0])
      _ ≤ CI*|p.1|^(-1 : ℝ)+(1/(2*|p.1|))*(CO*(K+K^(q+1))) :=
        add_le_add (hN p.1 hp.1) (mul_le_mul
          (div_le_div_of_nonneg_right hroot (by positivity)) hamp (abs_nonneg _) (by positivity))
      _ = _ := by rw [Real.rpow_neg_one]; ring
  · rw [(hpart p hp).1,abs_neg,abs_of_pos hT,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hOut p.2 hp.2) (Real.sqrt_nonneg _)).trans_eq ?_
    have hsplit : Real.sqrt (T/|p.1|) = T^(1/2 : ℝ)*|p.1|^(-(1/2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,Real.div_rpow hT.le hU.le,Real.rpow_neg hU.le]
      ring
    have hc : T^(1/2 : ℝ)*T^(-(1/2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hT,add_neg_cancel,Real.rpow_zero]
    have he : T^(1/2 : ℝ)*T^(a+1) = T^(a+3/2) := by
      rw [← Real.rpow_add hT]; congr 1; ring
    rw [hsplit]
    calc
      _ = CO*|p.1|^(-(1/2 : ℝ))*(T^(1/2 : ℝ)*T^(a+1)+|p.2|^q*(T^(1/2 : ℝ)*T^(-(1/2 : ℝ)))) := by ring
      _ = _ := by rw [he,hc,mul_one]

end CriticalCollapse.RrChainC
