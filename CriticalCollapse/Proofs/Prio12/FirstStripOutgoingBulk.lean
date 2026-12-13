module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini
public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

namespace CriticalCollapse.Prio12

open Set MeasureTheory

/-- Outgoing Cauchy–Schwarz with a real-power model factor on the closed
curved past. This is the linear forcing estimate used for the first-strip
A1 residual and the two mixed terms with the approximate scalar. -/
theorem strip2B_realFirstStripOutgoingLinear {uIn uE K β a b δ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    (hb : -1 < 2*b) (he : 0 < 2*a+2+β*(2*b+1)) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|g (s,w)|) ≤
      Real.sqrt (K^(2*b+1)/((2*b+1)*(2*a+2+β*(2*b+1)))) *
        |p.1|^((δ+2*a+2+β*(2*b+1))/2) := by
  intro VC uC D hg hA
  let e := 2*a+2+β*(2*b+1)
  let C := K^(2*b+1)/((2*b+1)*e)
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^(a+1/2)*|z.2|^b
  let G : ℝ × ℝ → ℝ := fun z => |z.1|^(-(1/2 : ℝ))*g z
  obtain ⟨t,⟨hT,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hp
  have ht : t < 0 := hT.2.trans_lt huE
  have hT' : uC p.2 = t := strip2B_realFirstStripMatchingTime hK hβ ht hCurve
  have hle : p.1 ≤ uC p.2 := hT.1.trans_eq hT'.symm
  have htop : uC p.2 < 0 := hT' ▸ ht
  have hp₂ : p.2 < 0 := hp.2.2.2.trans_lt (by
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hcU (d : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^d) D :=
    continuousOn_fst.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.1.2.trans_lt htop).ne).ne')
  have hcV (d : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.2|^d) D :=
    continuousOn_snd.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp₂).ne).ne')
  have hF : ContinuousOn F D := (hcU _).mul (hcV _)
  have hG : ContinuousOn G D := (hcU _).mul hg
  have hGP (s w : ℝ) : (G (s,w))^2 = |s|⁻¹*(g (s,w))^2 := by
    dsimp [G]
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg s)]
    norm_num [Real.rpow_neg_one]
  have hGA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, G (s,w)^2) ≤ |p.1|^δ := by
    simpa only [hGP] using hA
  have hFP (s w : ℝ) : (F (s,w))^2 = |s|^(2*a+1)*|w|^(2*b) := by
    dsimp [F]
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg s),
      ← Real.rpow_mul_natCast (abs_nonneg w)]
    push_cast
    rw [show (a+1/2)*2 = 2*a+1 by ring,mul_comm b]
  have hFeq : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)^2) =
      ∫ s in p.1..uC p.2, ∫ w in -(K*(-s)^β)..p.2, (-s)^(2*a+1)*(-w)^(2*b) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hs0 := hs.2.trans_lt htop
    have hVC : VC s = -(K*(-s)^β) := by dsimp [VC]; rw [abs_of_neg hs0]
    change (∫ w in VC s..p.2, F (s,w)^2) =
      ∫ w in -(K*(-s)^β)..p.2, (-s)^(2*a+1)*(-w)^(2*b)
    rw [← hVC]
    apply intervalIntegral.integral_congr
    intro w hw
    have hw0 : w < 0 := lt_of_le_of_lt hw.2
      (max_lt (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne) β))) hp₂)
    change F (s,w)^2 = (-s)^(2*a+1)*(-w)^(2*b)
    rw [hFP,abs_of_neg hs0,abs_of_neg hw0]
  have hFA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)^2) ≤ C*|p.1|^e := by
    rw [hFeq,abs_of_neg (hle.trans_lt htop)]
    have h := RiiEps.real_bulk_monomial_integral (K := K) (beta := β)
      (a := 2*a+1) (b := 2*b) hle htop hp₂.le hK hb (by linarith)
    simpa only [show 2*a+1+β*(2*b+1)+1 = e by dsimp [e]; ring] using h
  have hCS := strip2B_realFirstStripCauchy huE hK hβ hp hF hG hFA hGA
  have hProduct : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |F (s,w)*G (s,w)|) =
      ∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|g (s,w)| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hs0 : 0 < |s| := abs_pos.mpr (hs.2.trans_lt htop).ne
    apply intervalIntegral.integral_congr
    intro w _
    have hEq : F (s,w)*G (s,w) = (|s|^a*|w|^b)*g (s,w) := by
      dsimp [F,G]
      rw [show |s|^a = |s|^(a+1/2)*|s|^(-(1/2 : ℝ)) by
        rw [← Real.rpow_add hs0,add_neg_cancel_right]]
      ring
    change |F (s,w)*G (s,w)| = _
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^a*|w|^b)]
  rw [hProduct] at hCS
  have hBase : 0 < |p.1| := abs_pos.mpr (hle.trans_lt htop).ne
  calc
    _ ≤ _ := hCS
    _ = _ := by
      have hC : 0 ≤ C := div_nonneg (by positivity)
        (mul_nonneg (by linarith) he.le)
      rw [Real.sqrt_mul hC]
      simp only [Real.sqrt_eq_rpow,← Real.rpow_mul hBase.le]
      rw [mul_assoc,← Real.rpow_add hBase]
      dsimp [e,C]
      congr 2
      ring


/-- RR64B-CLOSE §3.2, rows 5 and 7 (L.1647 and L.1653–1654).
Both outgoing approximate-scalar contributions have constants uniform
in the real index and independent of the endpoints of the first strip. -/
theorem strip2B_realFirstStripOutgoingRows {n Kmax : ℝ} (hKmax : 1 ≤ Kmax) :
    ∀ {uIn uE K m a δ : ℝ}, uE < 0 → 0 < K → K ≤ Kmax →
    (15 : ℝ)/4 ≤ m → m ≤ n → 2*m*(1-a) = 1 →
    ∀ {p : ℝ × ℝ} {g : ℝ × ℝ → ℝ},
    let α := a*(a+1)
    let β := 2-α
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC uE} →
    |p.1| ≤ 1 → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a-1/2)*|w|^(m-1)*|g (s,w)|) ≤
      Kmax^(2*n)*|p.1|^((δ+3*a+α+1)/2) ∧
    ((∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(-α)*|w|^(2*m-1)*|g (s,w)|) +
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a+2-α)*|g (s,w)|)) ≤
      2*Kmax^(2*n)*|p.1|^((δ+4+2*a-α)/2) := by
  intro uIn uE K m a δ huE hK hKK hm hmn ha p g α β VC uC D hp hp1 hg hA
  have hm0 : 0 < m := by linarith
  have hsmall : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    nlinarith only [ha]
  have haL : 4/5 ≤ a := by
    have h : 1-a ≤ 1/5 := by
      rw [hsmall,div_le_iff₀ (by positivity : 0 < 2*m)]
      linarith
    linarith
  have haU : a ≤ 1 := by
    have h : 0 < 1/(2*m) := by positivity
    linarith
  have hβeq : β = (1-a)*(a+2) := by dsimp [β,α]; ring
  have hβ : 0 < β := by
    rw [hβeq,hsmall]
    exact mul_pos (by positivity) (by linarith only [haL])
  have hβm : 2*m*β = a+2 := by rw [hβeq,← mul_assoc,ha,one_mul]
  have hαU : α ≤ 2 := by dsimp [β] at hβ; linarith
  have hαL : 7/5 ≤ α := by dsimp [α]; nlinarith only [haL,sq_nonneg (a-4/5)]
  have hβ' : β = 2-α := rfl
  have hE5 : 2*(a-1/2)+2+β*(2*(m-1)+1) = 3*a+α+1 := by
    nlinarith only [hβ',hβm]
  have hE7 : 2*(-α)+2+β*(2*(2*m-1)+1) = 4+2*a-α := by
    nlinarith only [hβ',hβm]
  have hE7' : 2*(a+2-α)+2+β*(2*0+1) = 2*a+8-3*α := by
    rw [hβ']; ring
  have hC {q e : ℝ} (hq : 1 ≤ q) (hqn : q ≤ 4*n) (he : 1 ≤ e) :
      Real.sqrt (K^q/(q*e)) ≤ Kmax^(2*n) := by
    have hq0 : 0 ≤ q := by linarith
    have hprod : 1 ≤ q*e := by
      simpa using mul_le_mul hq he (by norm_num : (0:ℝ) ≤ 1) hq0
    have hbound : K^q/(q*e) ≤ Kmax^(4*n) := calc
      _ ≤ K^q := div_le_self (by positivity) hprod
      _ ≤ Kmax^q := Real.rpow_le_rpow hK.le hKK hq0
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hKmax hqn
    refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by linarith : 0 ≤ Kmax)]
    congr 1
    ring
  have h5 := strip2B_realFirstStripOutgoingLinear huE hK hβ (a := a-1/2) (b := m-1)
    (by linarith) (by rw [hE5]; linarith) hp hg hA
  have h7 := strip2B_realFirstStripOutgoingLinear huE hK hβ (a := -α) (b := 2*m-1)
    (by linarith) (by rw [hE7]; linarith) hp hg hA
  have h7' := strip2B_realFirstStripOutgoingLinear huE hK hβ (a := a+2-α) (b := 0)
    (by norm_num) (by rw [hE7']; linarith) hp hg hA
  rw [hE5,show δ+2*(a-1/2)+2+β*(2*(m-1)+1) = δ+(3*a+α+1) by linarith only [hE5],
    show δ+(3*a+α+1) = δ+3*a+α+1 by ring] at h5
  rw [hE7,show δ+2*(-α)+2+β*(2*(2*m-1)+1) = δ+(4+2*a-α) by linarith only [hE7],
    show δ+(4+2*a-α) = δ+4+2*a-α by ring] at h7
  rw [hE7',show δ+2*(a+2-α)+2+β*(2*0+1) = δ+(2*a+8-3*α) by linarith only [hE7'],
    show δ+(2*a+8-3*α) = δ+2*a+8-3*α by ring] at h7'
  have hp0 : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  have htail := Real.rpow_le_rpow_of_exponent_ge hp0 hp1
    (show (δ+4+2*a-α)/2 ≤ (δ+2*a+8-3*α)/2 by linarith)
  have H5 := h5.trans (mul_le_mul_of_nonneg_right
    (hC (by linarith) (by linarith) (by linarith)) (by positivity))
  have H7 := h7.trans (mul_le_mul_of_nonneg_right
    (hC (by linarith) (by linarith) (by linarith)) (by positivity))
  have H7' := h7'.trans (mul_le_mul
    (hC (by norm_num) (by linarith) (by linarith)) htail (by positivity) (by positivity))
  simp only [Real.rpow_zero,mul_one] at H7'
  refine ⟨H5,?_⟩
  calc
    _ ≤ Kmax^(2*n)*|p.1|^((δ+4+2*a-α)/2) +
        Kmax^(2*n)*|p.1|^((δ+4+2*a-α)/2) := add_le_add H7 H7'
    _ = _ := by ring


/-- RR64B-CLOSE §3.2, row 4 (L.1646).
The squared outgoing error is controlled by the outgoing bulk energy
using only the incoming coordinate order on the same curved past. -/
theorem strip2B_realFirstStripOutgoingSquare {uIn uE K β a δ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) (ha : -1 ≤ a) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*(g (s,w))^2) ≤
      |p.1|^(δ+a+1) := by
  intro VC uC D hg hA
  obtain ⟨t,⟨hT,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hp
  have ht : t < 0 := hT.2.trans_lt huE
  have hT' : uC p.2 = t := strip2B_realFirstStripMatchingTime hK hβ ht hCurve
  have htop : uC p.2 < 0 := hT' ▸ ht
  have hp0 : p.1 < 0 := hp.2.1.trans_lt huE
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^a*(g z)^2
  let G : ℝ × ℝ → ℝ := fun z => |z.1|⁻¹*(g z)^2
  have hF : ContinuousOn F D := (continuousOn_fst.abs.rpow_const
    (fun z hz => Or.inl (abs_pos.mpr (hz.1.2.trans_lt htop).ne).ne')).mul (hg.pow 2)
  have hG : ContinuousOn G D := (continuousOn_fst.abs.inv₀
    (fun z hz => (abs_pos.mpr (hz.1.2.trans_lt htop).ne).ne')).mul (hg.pow 2)
  have HF := strip2B_realFirstStripFubini huE hK hβ hp hF
  have HG := strip2B_realFirstStripFubini huE hK hβ hp hG
  have hD : IsCompact D := HF.2.2.2.2
  have hmono : (∫ z in D, F z) ≤ ∫ z in D, |p.1|^(a+1)*G z := by
    apply setIntegral_mono_on (hF.integrableOn_compact hD)
      ((continuousOn_const.mul hG).integrableOn_compact hD) hD.measurableSet
    intro z hz
    have hz0 := hz.1.2.trans_lt htop
    have hU : 0 < |z.1| := abs_pos.mpr hz0.ne
    have hle : |z.1| ≤ |p.1| := by
      rw [abs_of_neg hz0,abs_of_neg hp0]
      exact neg_le_neg hz.1.1
    have hpow : |z.1|^(a+1) ≤ |p.1|^(a+1) := Real.rpow_le_rpow hU.le hle (by linarith)
    have hEq : F z = |z.1|^(a+1)*G z := by
      dsimp [F,G]
      rw [← Real.rpow_neg_one,← mul_assoc, ← Real.rpow_add hU]
      congr 2
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hpow (by unfold G; positivity)
  calc
    _ = ∫ z in D, F z := HF.2.2.2.1
    _ ≤ ∫ z in D, |p.1|^(a+1)*G z := hmono
    _ = |p.1|^(a+1)*(∫ s in p.1..uC p.2, ∫ w in VC s..p.2, G (s,w)) := by
      rw [integral_const_mul,HG.2.2.2.1]
    _ ≤ |p.1|^(a+1)*|p.1|^δ := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (abs_pos.mpr hp0.ne)]
      congr 1
      ring

end CriticalCollapse.Prio12
