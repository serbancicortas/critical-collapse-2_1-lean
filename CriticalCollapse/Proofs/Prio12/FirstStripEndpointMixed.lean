module

public import CriticalCollapse.Proofs.Prio12.FirstStripEndpointWeight

@[expose] public section

namespace CriticalCollapse.Prio12

open Set

/-- RR64B-CLOSE §§3.2–3.3, rows 6 and 8. Split the weighted mixed product
by Cauchy–Schwarz, then use the matching-endpoint power on the incoming
factor. Both energies are evaluated on the same real-index past domain. -/
theorem strip2B_realFirstStripEndpointMixed {uIn uE K β q a b δ₁ δ₂ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    (ha : 2*a+1 ≤ q) (hb : -1 < 2*b+(2*a+1-q)/β) {p : ℝ × ℝ}
    (hp : p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)})
    {f g : ℝ × ℝ → ℝ} :
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    ContinuousOn f D → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ₁ →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^q*(f (s,w))^2) ≤ |p.1|^δ₂) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|f (s,w)*g (s,w)|) ≤
      Real.sqrt (K^(2*b+1)/(2*b+(2*a+1-q)/β+1))*
      |p.1|^((δ₁+δ₂+2*a+1-q+β*(2*b+1))/2) := by
  intro VC uC D hf hg hA hB
  let F : ℝ × ℝ → ℝ := fun z => |z.1|^(a+1/2)*|z.2|^b*f z
  let G : ℝ × ℝ → ℝ := fun z => |z.1|^(-(1/2 : ℝ))*g z
  obtain ⟨t,⟨hT,hCurve⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint huE hK hβ hp
  have ht : t < 0 := hT.2.trans_lt huE
  have hT' : uC p.2 = t := strip2B_realFirstStripMatchingTime hK hβ ht hCurve
  have hp₂ : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  have hU (z : ℝ × ℝ) (hz : z ∈ D) : 0 < |z.1| :=
    abs_pos.mpr ((hz.1.2.trans_eq hT').trans_lt ht).ne
  have hcU (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^e) D :=
    continuousOn_fst.abs.rpow_const (fun z hz => Or.inl (hU z hz).ne')
  have hcV (e : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.2|^e) D :=
    continuousOn_snd.abs.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.2.2.trans_lt hp₂).ne).ne')
  have hF : ContinuousOn F D := ((hcU _).mul (hcV _)).mul hf
  have hG : ContinuousOn G D := (hcU _).mul hg
  have hf2 := strip2B_realFirstStripEndpointWeight huE hK hβ
    (b := 2*b) (a := 2*a+1) ha hb hp (hf.pow 2) (fun z _ => sq_nonneg (f z)) hB
  have hFP (s w : ℝ) : (F (s,w))^2 = |s|^(2*a+1)*|w|^(2*b)*(f (s,w))^2 := by
    dsimp [F]
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (abs_nonneg s),
      ← Real.rpow_mul_natCast (abs_nonneg w)]
    norm_num
    rw [show (a+1/2)*2 = 2*a+1 by ring, mul_comm b]
    exact Or.inl rfl
  have hGP (s w : ℝ) : (G (s,w))^2 = |s|⁻¹*(g (s,w))^2 := by
    dsimp [G]
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg s)]
    norm_num [Real.rpow_neg_one]
  have hFA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, F (s,w)^2) ≤
      (K^(2*b+1)/(2*b+(2*a+1-q)/β+1))*|p.1|^(δ₂+(2*a+1)-q+β*(2*b+1)) := by
    simpa only [hFP, Pi.pow_apply] using hf2
  have hGA : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, G (s,w)^2) ≤ |p.1|^δ₁ := by
    simpa only [hGP] using hA
  have hCS := strip2B_realFirstStripCauchy huE hK hβ hp hF hG hFA hGA
  have hProduct : (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |F (s,w)*G (s,w)|) =
      ∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^a*|w|^b*|f (s,w)*g (s,w)| := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (hT.1.trans_eq hT'.symm)] at hs
    have hs0 : 0 < |s| := abs_pos.mpr ((hs.2.trans_eq hT').trans_lt ht).ne
    apply intervalIntegral.integral_congr
    intro w _
    have hEq : F (s,w)*G (s,w) = (|s|^a*|w|^b)*(f (s,w)*g (s,w)) := by
      dsimp [F,G]
      rw [show |s|^a = |s|^(a+1/2)*|s|^(-(1/2 : ℝ)) by
        rw [← Real.rpow_add hs0,add_neg_cancel_right]]
      ring
    change |F (s,w)*G (s,w)| = |s|^a*|w|^b*|f (s,w)*g (s,w)|
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |s|^a*|w|^b)]
  rw [hProduct] at hCS
  have hBase : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt huE).ne
  calc
    _ ≤ _ := hCS
    _ = _ := by
      have hcoeff : 0 ≤ K^(2*b+1)/(2*b+(2*a+1-q)/β+1) :=
        div_nonneg (by positivity) (by linarith)
      rw [Real.sqrt_mul hcoeff, mul_assoc]
      congr 1
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hBase.le, ← Real.rpow_add hBase]
      congr 1
      ring

end CriticalCollapse.Prio12
