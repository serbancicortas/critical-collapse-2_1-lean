module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.Prio12

open Set MeasureTheory

/-- RR64B-CLOSE §§3.2–3.3 (rows 6, 8 and 12).
For a negative excess incoming exponent, take the power at the matching
endpoint of each slice and integrate the resulting power in the outgoing
coordinate. The powers are evaluated on the actual curved past domain. -/
theorem strip2B_realFirstStripEndpointWeight {uIn uE K β q a b δ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    (ha : a ≤ q) (hb : -1 < b+(a-q)/β)
    {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D → (∀ z ∈ D, 0 ≤ f z) →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^q*f (s,w)) ≤ |p.1|^δ) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*f (s,w)) ≤
      (K^(b+1)/(b+(a-q)/β+1))*|p.1|^(δ+a-q+β*(b+1)) := by
  intro VC uC D hf hn hEnergy
  let e := (a-q)/β
  have hVW : VC p.1 ≤ p.2 := hp.2.2.1
  have hp2 : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hcurve (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      uC w ∈ Icc p.1 uE ∧ VC (uC w) = w := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ
      (p := (p.1,w)) ⟨hp.1,hp.2.1,hw.1,hw.2.trans hp.2.2.2⟩
    have heq : uC w = s := strip2B_realFirstStripMatchingTime hK hβ
      (hs.2.trans_lt huE) he
    rw [heq]
    exact ⟨hs,he⟩
  have htop := hcurve p.2 ⟨hVW,le_rfl⟩
  have hmono : StrictMonoOn VC (Iio (0 : ℝ)) := by
    intro x hx y hy hxy
    have hxy' : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg y) hxy' hβ) hK)
  have hseg (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) (s : ℝ) (hs : s ∈ Icc p.1 (uC w)) :
      (s,w) ∈ D := by
    have hwC := hcurve w hw
    have hw0 : uC w ∈ Iio (0 : ℝ) := hwC.1.2.trans_lt huE
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2.trans_lt hw0
    have ht0 : uC p.2 ∈ Iio (0 : ℝ) := htop.1.2.trans_lt huE
    have hle := (hmono.le_iff_le hw0 ht0).1 (by rw [hwC.2,htop.2]; exact hw.2)
    exact ⟨⟨hs.1,hs.2.trans hle⟩,hwC.2 ▸ hmono.monotoneOn hs0 hw0 hs.2,hw.2⟩
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^a*|z.2|^b*f z
  have hcontU (d : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^d) D :=
    continuousOn_fst.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr ((hz.1.2.trans htop.1.2).trans_lt huE).ne).ne')
  have hF : ContinuousOn F D := ((hcontU a).mul (continuousOn_snd.abs.rpow_const
    (fun z hz => Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp2).ne).ne'))).mul hf
  have HF := strip2B_realFirstStripFubini huE hK hβ hp hF
  let L (w : ℝ) := K^(-e)*(-w)^(b+e)
  have hcol (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      (∫ s in p.1..uC w, F (s,w)) ≤ L w*|p.1|^δ := by
    have hw0 : w < 0 := hw.2.trans_lt hp2
    have hC := (hcurve w hw).1
    have ht0 : uC w < 0 := hC.2.trans_lt huE
    have hscale : |uC w|^(a-q) * |w|^b = L w := by
      rw [abs_of_neg ht0,abs_of_neg hw0]
      change (-(-((|w|/K)^(1/β))))^(a-q)*(-w)^b = _
      rw [neg_neg]
      have hwpos := neg_pos.mpr hw0
      rw [abs_of_neg hw0,← Real.rpow_mul (div_nonneg hwpos.le hK.le),
        show 1/β*(a-q) = e by dsimp [e]; ring,
        Real.div_rpow hwpos.le hK.le,div_eq_mul_inv]
      dsimp [L]
      rw [Real.rpow_neg hK.le, Real.rpow_add hwpos]
      ring
    have hmap : MapsTo (fun s : ℝ => (s,w)) (Icc p.1 (uC w)) D :=
      fun s hs => hseg w hw s hs
    have hc : ContinuousOn (fun s : ℝ => (s,w)) (Icc p.1 (uC w)) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hM : IntervalIntegrable (fun s : ℝ => F (s,w)) volume p.1 (uC w) :=
      (hF.comp hc hmap).intervalIntegrable_of_Icc hC.1
    have hN : IntervalIntegrable (fun s : ℝ => L w*(|s|^q*f (s,w))) volume p.1 (uC w) :=
      (continuousOn_const.mul (((hcontU q).mul hf).comp hc hmap)
      : ContinuousOn (fun s : ℝ => L w*(|s|^q*f (s,w))) _).intervalIntegrable_of_Icc hC.1
    calc
      _ ≤ ∫ s in p.1..uC w, L w*(|s|^q*f (s,w)) := by
        apply intervalIntegral.integral_mono_on hC.1 hM hN
        intro s hs
        have hs0 : s < 0 := hs.2.trans_lt ht0
        have hsabs : |uC w| ≤ |s| := by
          rw [abs_of_neg hs0,abs_of_neg ht0]
          exact neg_le_neg hs.2
        have hpow := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht0.ne) hsabs
          (sub_nonpos.mpr ha : a-q ≤ 0)
        have hwf := hn _ (hseg w hw s hs)
        calc
          F (s,w) = (|s|^(a-q)*|w|^b)*(|s|^q*f (s,w)) := by
            dsimp [F]
            rw [show |s|^a = |s|^(a-q)*|s|^q by
              rw [← Real.rpow_add (abs_pos.mpr hs0.ne),sub_add_cancel]]
            ring
          _ ≤ _ := by
            rw [← hscale]
            gcongr
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hEnergy w hw)
          (mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (neg_pos.mpr hw0).le _))
  have hL : ContinuousOn (fun w : ℝ => L w*|p.1|^δ) (Icc (VC p.1) p.2) :=
    (continuousOn_const.mul (continuousOn_id.neg.rpow_const (fun w hw =>
      Or.inl (neg_pos.mpr (hw.2.trans_lt hp2)).ne'))).mul continuousOn_const
  have hU : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  have hExp : e*β = a-q := by dsimp [e]; exact div_mul_cancel₀ _ hβ.ne'
  change (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)) ≤ _
  calc
    _ = ∫ w in VC p.1..p.2, ∫ s in p.1..uC w, F (s,w) := HF.2.2.1
    _ ≤ ∫ w in VC p.1..p.2, L w*|p.1|^δ :=
      intervalIntegral.integral_mono_on hVW HF.2.1 (hL.intervalIntegrable_of_Icc hVW) hcol
    _ = (K^(-e)*|p.1|^δ)*(∫ w in VC p.1..p.2, (-w)^(b+e)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro w _
      dsimp [L]
      ring
    _ ≤ (K^(-e)*|p.1|^δ)*((-(VC p.1))^(b+e+1)/(b+e+1)) :=
      mul_le_mul_of_nonneg_left (RiiEps.negative_power_integral_upper hb hp2.le) (by positivity)
    _ = _ := by
      change _ * ((-(-(K*|p.1|^β)))^(b+e+1)/(b+e+1)) = _
      rw [neg_neg]
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le β),← Real.rpow_mul hU.le]
      have hKpow : K^(-e)*K^(b+e+1) = K^(b+1) := by
        rw [← Real.rpow_add hK]
        congr 1
        ring
      have hUpow : |p.1|^δ*|p.1|^(β*(b+e+1)) = |p.1|^(δ+a-q+β*(b+1)) := by
        rw [← Real.rpow_add hU]
        congr 1
        linarith only [hExp]
      calc
        _ = (K^(-e)*K^(b+e+1))/(b+e+1) * (|p.1|^δ*|p.1|^(β*(b+e+1))) := by ring
        _ = _ := by rw [hKpow, hUpow]

end CriticalCollapse.Prio12
