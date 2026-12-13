module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory

private theorem jBulkProduct {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f Q) (hg : ContinuousOn g Q)
    {x A B d e : ℝ} (hx : 0 < x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₂f : (∫ z in Q, (f z)^2) ≤ A*x^d)
    (h₂g : (∫ z in Q, (g z)^2) ≤ B*x^e) :
    (∫ z in Q, |f z*g z|) ≤ (Real.sqrt A*Real.sqrt B)*x^((d+e)/2) := by
  have hLp {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F Q) :
      MemLp F 2 (volume.restrict Q) :=
    (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable hQ.measurableSet)).2
      ((hF.pow 2).integrableOn_compact (μ := volume) hQ)
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (by simpa using hLp hf) (by simpa using hLp hg)
  have hCS' : (∫ z in Q, |f z*g z|) ≤
      Real.sqrt (∫ z in Q, (f z)^2)*Real.sqrt (∫ z in Q, (g z)^2) := by
    simpa only [Real.norm_eq_abs,← abs_mul,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hCS
  calc
    _ ≤ Real.sqrt (A*x^d)*Real.sqrt (B*x^e) :=
      hCS'.trans (mul_le_mul (Real.sqrt_le_sqrt h₂f) (Real.sqrt_le_sqrt h₂g)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul hA, Real.sqrt_mul hB]
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      rw [show (A^(1/2:ℝ)*x^(d*(1/2)))*(B^(1/2:ℝ)*x^(e*(1/2))) =
        (A^(1/2:ℝ)*B^(1/2:ℝ))*(x^(d*(1/2))*x^(e*(1/2))) by ring,
        ← Real.rpow_add hx]
      congr 2
      ring

/-- RR-64-B1 (RR-64-B §3.3, L.1601). All four scalar products in the bulk
part of the J estimate obey one power bound on the curved real-index strip.
The coefficient is chosen before the real index, the endpoints, and the fields. -/
theorem rr64b1_realJScalarBulk {n Kmax M : ℝ}
    (hn : 4 ≤ n) (hKmax : 1 ≤ Kmax) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {m a K uIn uEnd : ℝ},
      15/4 ≤ m → m ≤ n → 2*m*(1-a) = 1 → 0 < K → K ≤ Kmax → uEnd < 0 →
      let β := 2-a*(a+1)
      let δ₁ := 2+(4*m-1)/(8*m^2)
      let δ₂ := (5*m-1)/(4*m^2)
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun V : ℝ => -(|V|/K)^(1/β)
      ∀ {p : ℝ × ℝ},
      p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uEnd ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC uEnd} →
      |p.1| ≤ 1 →
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
      ∀ {f g F G : ℝ × ℝ → ℝ},
      ContinuousOn f Q → ContinuousOn g Q → ContinuousOn F Q → ContinuousOn G Q →
      (∀ z ∈ Q, |F z| ≤ M*|z.1|⁻¹ ∧ |G z| ≤ M*(|z.1|^(-(1/2:ℝ))*|z.2|^(m-1))) →
      (∫ z in Q, |z.1|⁻¹*(g z)^2) ≤ |p.1|^δ₁ →
      (∀ V ∈ Icc (VC p.1) p.2, (∫ u in p.1..uC V, |u|^a*(f (u,V))^2) ≤ |p.1|^δ₂) →
      (∫ z in Q, |(F z+f z)*(G z+g z)|) ≤ C*|p.1|^β := by
  let B := (2*n+10)*Kmax^(2*n+1)
  have hB1 : 1 ≤ B := by
    have h := Real.one_le_rpow hKmax (show 0 ≤ 2*n+1 by linarith)
    dsimp [B]
    nlinarith only [hn,h,mul_nonneg (show 0 ≤ 2*n+9 by linarith) (sub_nonneg.mpr h)]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  refine ⟨(M^2+2*M+1)*B, by positivity, ?_⟩
  intro m a K uIn uEnd hm hmn ha hK hKK huEnd β δ₁ δ₂ VC uC p hp hp1 Q f g F G hf hg hF hG hApprox hA1 hA2
  have hm0 : 0 < m := by linarith
  have ha_gap : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    nlinarith only [ha]
  have ha1 : a < 1 := by linarith only [ha_gap, one_div_pos.mpr (by positivity : 0 < 2*m)]
  have ha0 : 4/5 ≤ a := by
    have h : 1/(2*m) ≤ 1/5 := (div_le_iff₀ (by positivity : 0 < 2*m)).mpr (by linarith)
    linarith only [ha_gap,h]
  have hβform : β = (1-a)*(a+2) := by dsimp [β]; ring
  have hβ : 0 < β := by rw [hβform]; exact mul_pos (by linarith) (by linarith)
  have hβm : β*m = (a+2)/2 := by
    rw [hβform]
    nlinarith only [congrArg (fun x : ℝ => x*(a+2)) ha]
  have hβlower : 1/n ≤ β := by
    apply (div_le_iff₀ (by linarith : 0 < n)).mpr
    nlinarith only [hβm,ha0,mul_nonneg hβ.le (sub_nonneg.mpr hmn)]
  have hαlower : 7/5 ≤ a*(a+1) := by nlinarith only [ha0,sq_nonneg (a-4/5)]
  have hβupper : β ≤ 3/5 := by dsimp [β]; linarith only [hαlower]
  have hd₁ : 2 ≤ δ₁ := by
    dsimp [δ₁]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  have hd₂ : 0 ≤ δ₂ := div_nonneg (by linarith) (by positivity)
  obtain ⟨t,⟨ht,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huEnd hK hβ hp
  have ht0 : t < 0 := ht.2.trans_lt huEnd
  have hTop : uC p.2 = t := strip2B_realFirstStripMatchingTime hK hβ ht0 hCurve
  have hle : p.1 ≤ uC p.2 := hTop ▸ ht.1
  have htop0 : uC p.2 < 0 := hTop ▸ ht0
  have hx : 0 < |p.1| := abs_pos.mpr (hle.trans_lt htop0).ne
  have hp₂ : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) β)))
  have hnegU (z : ℝ × ℝ) (hz : z ∈ Q) : z.1 < 0 := hz.1.2.trans_lt htop0
  have hnegV (z : ℝ × ℝ) (hz : z ∈ Q) : z.2 < 0 := hz.2.2.trans_lt hp₂
  have hpowU (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) Q :=
    continuousOn_fst.abs.rpow_const (fun z hz => Or.inl (abs_ne_zero.mpr (hnegU z hz).ne))
  have hpowV (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.2|^e) Q :=
    continuousOn_snd.abs.rpow_const (fun z hz => Or.inl (abs_ne_zero.mpr (hnegV z hz).ne))
  have hFub {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H Q) :
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, H (s,w)) =
        ∫ z in Q, H z := (strip2B_realFirstStripFubini huEnd hK hβ hp hH).2.2.2.1
  have hQ : IsCompact Q :=
    (strip2B_realFirstStripFubini huEnd hK hβ hp hf).2.2.2.2
  have hKpow {e : ℝ} (he : 0 ≤ e) (hEn : e ≤ 2*n+1) :
      K^e ≤ Kmax^(2*n+1) :=
    (Real.rpow_le_rpow hK.le hKK he).trans (Real.rpow_le_rpow_of_exponent_le hKmax hEn)
  have hMon {i j : ℝ} (hj : -1 < j) (hij : 0 < i+β*(j+1)+1) :
      (∫ z in Q, |z.1|^i*|z.2|^j) ≤
        (K^(j+1)/((j+1)*(i+β*(j+1)+1)))*|p.1|^(i+β*(j+1)+1) := by
    rw [← hFub (H := fun z => |z.1|^i*|z.2|^j) ((hpowU i).mul (hpowV j))]
    have hEq : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^i*|w|^j) =
        ∫ s in p.1..uC p.2, ∫ w in -(K*(-s)^β)..p.2, (-s)^i*(-w)^j := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hle] at hs
      have hs0 := hs.2.trans_lt htop0
      have hc : VC s = -(K*(-s)^β) := by dsimp [VC]; rw [abs_of_neg hs0]
      change (∫ w in VC s..p.2, |s|^i*|w|^j) =
        ∫ w in -(K*(-s)^β)..p.2, (-s)^i*(-w)^j
      rw [← hc]
      apply intervalIntegral.integral_congr
      intro w hw
      have hw0 : w < 0 := hw.2.trans_lt
        (max_lt (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne) β))) hp₂)
      dsimp only
      rw [abs_of_neg hs0,abs_of_neg hw0]
    rw [hEq,abs_of_neg (hle.trans_lt htop0)]
    exact RiiEps.real_bulk_monomial_integral hle htop0 hp₂.le hK hj (by linarith)
  have hModel {i j : ℝ} (hj : 1 ≤ j+1) (hjn : j+1 ≤ 2*n+1)
      (he : 1/2 ≤ i+β*(j+1)+1) :
      (∫ z in Q, |z.1|^i*|z.2|^j) ≤ B*|p.1|^(i+β*(j+1)+1) := by
    apply (hMon (by linarith only [hj]) (by linarith only [he])).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (mul_pos (by linarith only [hj]) (by linarith only [he]))).mpr
    have hden : 1/2 ≤ (j+1)*(i+β*(j+1)+1) := by
      nlinarith only [hj,he,mul_nonneg (show 0 ≤ j by linarith only [hj])
        (show 0 ≤ i+β*(j+1)+1 by linarith only [he])]
    apply (hKpow (by linarith only [hj]) hjn).trans
    dsimp only [B]
    calc
      _ ≤ (2*n+10)*(1/2)*Kmax^(2*n+1) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hden (show 0 ≤ (2*n+10)*Kmax^(2*n+1) by positivity) using 1
        ring
  have hApproxModel : (∫ z in Q, |z.1|^(-(3/2:ℝ))*|z.2|^(m-1)) ≤
      B*|p.1|^((a+1)/2) := by
    have he : -(3/2:ℝ)+β*(m-1+1)+1 = (a+1)/2 := by
      rw [sub_add_cancel]; linarith only [hβm]
    have H := hModel (i := -(3/2:ℝ)) (j := m-1) (by linarith) (by linarith)
      (by rw [he]; linarith)
    rwa [he] at H
  have hOutgoingModel : (∫ z in Q, |z.1|^(-1:ℝ)) ≤ B*|p.1|^β := by
    have H := hMon (i := -1) (j := 0) (by norm_num) (by linarith only [hβ])
    norm_num at H
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hβ).mpr
    have hKle : K ≤ Kmax^(2*n+1) := by
      simpa only [Real.rpow_one] using hKpow (e := 1) (by norm_num) (by linarith)
    apply hKle.trans
    dsimp only [B]
    calc
      _ ≤ ((2*n+10)*β)*Kmax^(2*n+1) := by
        apply le_mul_of_one_le_left (by positivity)
        have h := (div_le_iff₀ (show 0 < n by linarith)).mp hβlower
        nlinarith only [h,hβ]
      _ = _ := by ring
  have hIncomingModel : (∫ z in Q, |z.1|^(-1-a)*|z.2|^(2*m-2)) ≤
      B*|p.1|^(2-β) := by
    have he : -1-a+β*(2*m-2+1)+1 = 2-β := by nlinarith only [hβm]
    have H := hModel (i := -1-a) (j := 2*m-2) (by linarith) (by linarith)
      (by rw [he]; linarith only [hβupper])
    rwa [he] at H
  have hInEnergy {i : ℝ} (hi : a ≤ i) :
      (∫ z in Q, |z.1|^i*(f z)^2) ≤ B*|p.1|^(δ₂+i-a+β) := by
    rw [← hFub (H := fun z => |z.1|^i*(f z)^2) ((hpowU i).mul (hf.pow 2))]
    have H := strip2B_realFirstStripIncomingSquare huEnd hK hβ (q := a) (a := i) (b := 0)
      (by norm_num) (by simpa using hi) hp hf hA2
    simp only [Real.rpow_zero,mul_one,mul_zero,add_zero,Real.rpow_one,zero_add] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (by
        calc
          K ≤ Kmax := hKK
          _ ≤ Kmax^(2*n+1) := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hKmax
              (show 1 ≤ 2*n+1 by linarith)
          _ ≤ B := le_mul_of_one_le_left (by positivity) (by linarith))
      (by positivity))
  let U₁ := fun z : ℝ × ℝ => |z.1|^(-(1/2:ℝ))*g z
  let U₂ := fun z : ℝ × ℝ => |z.1|^(-(1/2:ℝ))
  let U₃ := fun z : ℝ × ℝ => |z.1|^(1/2:ℝ)*f z
  let W₁ := fun z : ℝ × ℝ => |z.1|^(a/2)*f z
  let W₂ := fun z : ℝ × ℝ => |z.1|^(-(1/2:ℝ)-a/2)*|z.2|^(m-1)
  have hU₁ : ContinuousOn U₁ Q := (hpowU _).mul hg
  have hU₂ : ContinuousOn U₂ Q := hpowU _
  have hU₃ : ContinuousOn U₃ Q := (hpowU _).mul hf
  have hW₁ : ContinuousOn W₁ Q := (hpowU _).mul hf
  have hW₂ : ContinuousOn W₂ Q := (hpowU _).mul (hpowV _)
  have hU₁sq : (∫ z in Q, (U₁ z)^2) ≤ 1*|p.1|^δ₁ := by
    simpa only [U₁,mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),
      Nat.cast_ofNat,show -(1/2:ℝ)*2 = -1 by norm_num,Real.rpow_neg_one,one_mul] using hA1
  have hU₂sq : (∫ z in Q, (U₂ z)^2) ≤ B*|p.1|^β := by
    simpa only [U₂,← Real.rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat,
      show -(1/2:ℝ)*2 = -1 by norm_num] using hOutgoingModel
  have hU₃sq : (∫ z in Q, (U₃ z)^2) ≤ B*|p.1|^(δ₂+1-a+β) := by
    simpa only [U₃,mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat,
      show (1/2:ℝ)*2 = 1 by norm_num,Real.rpow_one] using hInEnergy ha1.le
  have hW₁sq : (∫ z in Q, (W₁ z)^2) ≤ B*|p.1|^(δ₂+β) := by
    simpa only [W₁,mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat,
      show a/2*2 = a by ring,add_sub_cancel_right] using hInEnergy (le_refl a)
  have hW₂sq : (∫ z in Q, (W₂ z)^2) ≤ B*|p.1|^(2-β) := by
    simpa only [W₂,mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat,
      show (-(1/2:ℝ)-a/2)*2 = -1-a by ring, show (m-1)*2 = 2*m-2 by ring] using hIncomingModel
  have hScale {e : ℝ} (he : β ≤ e) : |p.1|^e ≤ |p.1|^β :=
    Real.rpow_le_rpow_of_exponent_ge hx hp1 he
  have hSqrt : Real.sqrt B ≤ B := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hB.le,by nlinarith only [mul_le_mul_of_nonneg_right hB1 hB.le]⟩
  have h₁ := hApproxModel.trans (mul_le_mul_of_nonneg_left
    (hScale (by linarith only [ha0,hβupper])) hB.le)
  have h₂ : (∫ z in Q, |U₁ z*U₂ z|) ≤ B*|p.1|^β := (jBulkProduct hQ hU₁ hU₂ hx zero_le_one hB.le hU₁sq hU₂sq).trans
    (by
      rw [Real.sqrt_one,one_mul]
      exact mul_le_mul hSqrt (hScale (by linarith only [hβupper,hd₁])) (by positivity) hB.le)
  have h₃ : (∫ z in Q, |W₁ z*W₂ z|) ≤ B*|p.1|^β := (jBulkProduct hQ hW₁ hW₂ hx hB.le hB.le hW₁sq hW₂sq).trans
    (by
      rw [Real.mul_self_sqrt hB.le]
      exact mul_le_mul_of_nonneg_left (hScale (by linarith only [hβupper,hd₂])) hB.le)
  have h₄ : (∫ z in Q, |U₃ z*U₁ z|) ≤ B*|p.1|^β := (jBulkProduct hQ hU₃ hU₁ hx hB.le zero_le_one hU₃sq hU₁sq).trans
    (by
      rw [Real.sqrt_one,mul_one]
      exact mul_le_mul hSqrt (hScale (by linarith only [hβupper,hd₁,hd₂,ha1])) (by positivity) hB.le)
  let P := fun z : ℝ × ℝ => |z.1|^(-(3/2:ℝ))*|z.2|^(m-1)
  have hP : ContinuousOn P Q := (hpowU _).mul (hpowV _)
  have hmaj (z : ℝ × ℝ) (hz : z ∈ Q) :
      |(F z+f z)*(G z+g z)| ≤ M^2*P z+M*|U₁ z*U₂ z|+M*|W₁ z*W₂ z|+|U₃ z*U₁ z| := by
    have hUz := abs_pos.mpr (hnegU z hz).ne
    have hEq₂ : |U₁ z*U₂ z| = |z.1|⁻¹ * |g z| := by
      dsimp only [U₁,U₂]
      rw [mul_right_comm,← Real.rpow_add hUz,show -(1/2:ℝ)+ -(1/2) = -1 by norm_num,
        Real.rpow_neg_one,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |z.1|⁻¹)]
    have hEq₃ : |W₁ z*W₂ z| = (|z.1|^(-(1/2:ℝ))*|z.2|^(m-1))*|f z| := by
      dsimp only [W₁,W₂]
      rw [show |z.1|^(a/2)*f z*(|z.1|^(-(1/2:ℝ)-a/2)*|z.2|^(m-1)) =
        ((|z.1|^(a/2)*|z.1|^(-(1/2:ℝ)-a/2))*|z.2|^(m-1))*f z by ring,
        ← Real.rpow_add hUz,show a/2+ (-(1/2:ℝ)-a/2) = -(1/2) by ring,
        abs_mul,abs_of_nonneg (by positivity : 0 ≤ |z.1|^(-(1/2:ℝ))*|z.2|^(m-1))]
    have hEq₄ : |U₃ z*U₁ z| = |f z| * |g z| := by
      dsimp only [U₃,U₁]
      rw [show |z.1|^(1/2:ℝ)*f z*(|z.1|^(-(1/2:ℝ))*g z) =
        (|z.1|^(1/2:ℝ)*|z.1|^(-(1/2:ℝ)))*(f z*g z) by ring,
        ← Real.rpow_add hUz,add_neg_cancel,Real.rpow_zero,one_mul,abs_mul]
    have hpEq : |z.1|⁻¹*(|z.1|^(-(1/2:ℝ))*|z.2|^(m-1)) = P z := by
      dsimp only [P]
      rw [← Real.rpow_neg_one,← mul_assoc,← Real.rpow_add hUz]
      congr 2
      ring
    obtain ⟨hFz,hGz⟩ := hApprox z hz
    calc
      _ ≤ (|F z|+|f z|)*(|G z|+|g z|) := by
        rw [abs_mul]
        gcongr <;> apply abs_add_le
      _ ≤ (M*|z.1|⁻¹+|f z|)*(M*(|z.1|^(-(1/2:ℝ))*|z.2|^(m-1))+|g z|) := by
        gcongr
      _ = _ := by rw [hEq₂,hEq₃,hEq₄,← hpEq]; ring
  have iP := hP.integrableOn_compact (μ := volume) hQ
  have i₂ := ((hU₁.mul hU₂).abs).integrableOn_compact (μ := volume) hQ
  have i₃ := ((hW₁.mul hW₂).abs).integrableOn_compact (μ := volume) hQ
  have i₄ := ((hU₃.mul hU₁).abs).integrableOn_compact (μ := volume) hQ
  have hInt := setIntegral_mono_on
    (((hF.add hf).mul (hG.add hg)).abs.integrableOn_compact (μ := volume) hQ)
    ((((iP.const_mul (M^2)).add (i₂.const_mul M)).add (i₃.const_mul M)).add i₄)
    hQ.measurableSet hmaj
  simp only [Pi.add_apply, Pi.mul_apply] at hInt
  have hsum₁ := integral_add (iP.const_mul (M^2)) (i₂.const_mul M)
  have hsum₂ := integral_add ((iP.const_mul (M^2)).add (i₂.const_mul M)) (i₃.const_mul M)
  have hsum₃ := integral_add (((iP.const_mul (M^2)).add (i₂.const_mul M)).add (i₃.const_mul M)) i₄
  simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul] at hsum₁ hsum₂ hsum₃
  rw [hsum₃,hsum₂,hsum₁] at hInt
  calc
    _ ≤ _ := hInt
    _ ≤ M^2*(B*|p.1|^β)+M*(B*|p.1|^β)+M*(B*|p.1|^β)+B*|p.1|^β := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg M))
        (mul_le_mul_of_nonneg_left h₂ hM)) (mul_le_mul_of_nonneg_left h₃ hM)) h₄
    _ = _ := by ring

end CriticalCollapse.Prio12
