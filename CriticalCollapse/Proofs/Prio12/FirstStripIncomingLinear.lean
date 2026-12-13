module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section

namespace CriticalCollapse.Prio12

open Set MeasureTheory

/-- A weighted incoming slice estimate on a closed negative interval.
The monomial factor may be bounded from either endpoint of the interval. -/
theorem strip2B_firstStripIncomingLinearSlice {u t q a A M : ℝ}
    (hut : u ≤ t) (ht : t < 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc u t))
    (hA : (∫ s in u..t, |s|^q*f s^2) ≤ A)
    (hM : (∫ s in u..t, (-s)^(2*a-q)) ≤ M) :
    (∫ s in u..t, |s|^a*|f s|) ≤ Real.sqrt A*Real.sqrt M := by
  let F (s : ℝ) := |s|^(q/2)*|f s|
  let G (s : ℝ) := |s|^(a-q/2)
  have hU (s : ℝ) (hs : s ∈ Icc u t) : 0 < |s| :=
    abs_pos.mpr (hs.2.trans_lt ht).ne
  have hpow (b : ℝ) : ContinuousOn (fun s : ℝ => |s|^b) (Icc u t) :=
    continuousOn_id.abs.rpow_const (fun s hs => Or.inl (hU s hs).ne')
  have hF : ContinuousOn F (Icc u t) := (hpow _).mul hf.abs
  have hG : ContinuousOn G (Icc u t) := hpow _
  have hFG : (∫ s in u..t, F s*G s) = ∫ s in u..t, |s|^a*|f s| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hut] at hs
    change F s*G s = _
    calc
      _ = (|s|^(q/2)*|s|^(a-q/2))*|f s| := by dsimp [F,G]; ring
      _ = _ := by rw [← Real.rpow_add (hU s hs),show q/2+(a-q/2) = a by ring]
  have hF2 : (∫ s in u..t, F s^2) = ∫ s in u..t, |s|^q*f s^2 := by
    apply intervalIntegral.integral_congr
    intro s _
    change F s^2 = _
    dsimp [F]
    rw [mul_pow,sq_abs,← Real.rpow_mul_natCast (abs_nonneg s)]
    push_cast
    rw [show q/2*2 = q by ring]
  have hG2 : (∫ s in u..t, G s^2) = ∫ s in u..t, (-s)^(2*a-q) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hut] at hs
    change G s^2 = _
    dsimp [G]
    rw [← Real.rpow_mul_natCast (abs_nonneg s), abs_of_neg (hs.2.trans_lt ht)]
    push_cast
    rw [show (a-q/2)*2 = 2*a-q by ring]
  have hCS := (le_abs_self _).trans (Ri211.interval_abs_schwarz hut hF hG)
  rw [hFG,hF2,hG2] at hCS
  rw [Real.sqrt_mul (intervalIntegral.integral_nonneg hut
    (fun s _ => mul_nonneg (by positivity : 0 ≤ |s|^q) (sq_nonneg (f s))))] at hCS
  exact hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hM)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Incoming linear terms on the curved past of the first strip. The
exponent e records the use of the matching endpoint in the slice estimate.
It is zero for a bound taken at the initial endpoint. -/
theorem strip2B_realFirstStripIntegrateIncomingLinear {uIn uE K β a b e δ C : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    (hb : -1 < b+e/β) (hC : 0 ≤ C) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D →
    (∀ w ∈ Icc (VC p.1) p.2,
      (∫ s in p.1..uC w, |s|^a*|f (s,w)|) ≤ C*|p.1|^δ*|uC w|^e) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|f (s,w)|) ≤
      (C*K^(b+1)/(b+e/β+1))*|p.1|^(δ+e+β*(b+1)) := by
  intro VC uC D hf hslice
  let q := b+e/β
  have hV := hp.2.2.1
  have hp2 : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hU : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  obtain ⟨t,⟨hT,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hp
  have htop : uC p.2 < 0 := (strip2B_realFirstStripMatchingTime hK hβ
    (hT.2.trans_lt huE) hCurve).trans_lt (hT.2.trans_lt huE)
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^a*|z.2|^b*|f z|
  have hF : ContinuousOn F D :=
    ((continuousOn_fst.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.1.2.trans_lt htop).ne).ne')).mul
      (continuousOn_snd.abs.rpow_const (fun z hz =>
        Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp2).ne).ne'))).mul hf.abs
  have HF := strip2B_realFirstStripFubini huE hK hβ hp hF
  let L := C*|p.1|^δ*K^(-e/β)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
  have hmajor : ContinuousOn (fun w : ℝ => L*(-w)^q) (Icc (VC p.1) p.2) :=
    continuousOn_const.mul (continuousOn_id.neg.rpow_const (fun w hw =>
      Or.inl (neg_pos.mpr (hw.2.trans_lt hp2)).ne'))
  have hcol (w : ℝ) (hw : w ∈ Icc (VC p.1) p.2) :
      (∫ s in p.1..uC w, F (s,w)) ≤ L*(-w)^q := by
    have hw0 := hw.2.trans_lt hp2
    have hwpos := neg_pos.mpr hw0
    have hpow : |uC w|^e = (-w)^(e/β)*K^(-e/β) := by
      dsimp [uC]
      rw [abs_neg,abs_of_nonneg (by positivity),abs_of_neg hw0,
        ← Real.rpow_mul (div_nonneg hwpos.le hK.le),
        show 1/β*e = e/β by ring,Real.div_rpow hwpos.le hK.le, div_eq_mul_inv,
        ← Real.rpow_neg hK.le,neg_div]
    have heq : (∫ s in p.1..uC w, F (s,w)) =
        |w|^b*(∫ s in p.1..uC w, |s|^a*|f (s,w)|) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [F]
      ring
    rw [heq]
    calc
      _ ≤ |w|^b*(C*|p.1|^δ*|uC w|^e) :=
        mul_le_mul_of_nonneg_left (hslice w hw) (by positivity)
      _ = _ := by
        rw [hpow,abs_of_neg hw0]
        dsimp [L,q]
        rw [Real.rpow_add hwpos]
        ring
  have hKE : K^(-e/β)*K^(q+1) = K^(b+1) := by
    rw [← Real.rpow_add hK]
    dsimp [q]
    congr 1
    ring
  have hUE : |p.1|^δ*|p.1|^(β*(q+1)) = |p.1|^(δ+e+β*(b+1)) := by
    rw [← Real.rpow_add hU]
    dsimp [q]
    congr 1
    field_simp [hβ.ne']
    ring
  calc
    _ = ∫ w in VC p.1..p.2, ∫ s in p.1..uC w, F (s,w) := HF.2.2.1
    _ ≤ ∫ w in VC p.1..p.2, L*(-w)^q :=
      intervalIntegral.integral_mono_on hV HF.2.1 (hmajor.intervalIntegrable_of_Icc hV) hcol
    _ = L*(∫ w in VC p.1..p.2, (-w)^q) := intervalIntegral.integral_const_mul _ _
    _ ≤ L*((-(VC p.1))^(q+1)/(q+1)) :=
      mul_le_mul_of_nonneg_left (RiiEps.negative_power_integral_upper hb hp2.le) hL
    _ = _ := by
      dsimp only [VC,L]
      rw [neg_neg,Real.mul_rpow hK.le (Real.rpow_nonneg hU.le β),← Real.rpow_mul hU.le]
      calc
        _ = (C*(K^(-e/β)*K^(q+1))/(q+1))*(|p.1|^δ*|p.1|^(β*(q+1))) := by ring
        _ = _ := by rw [hKE,hUE]

end CriticalCollapse.Prio12
