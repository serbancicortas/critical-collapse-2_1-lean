module

public import CriticalCollapse.Proofs.RrChainB.ChartSubinterval
public import CriticalCollapse.Proofs.RrChainC.CurveJetTransfer

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2 and (3.2)). On a smooth outgoing
subinterval, the jets computed by the weighted derivative operator are
the within-domain derivatives of the field in the actual normalized chart. -/
theorem rrF1T2_normalizedJetPullback {H F f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (Real.exp (H y)) (Icc a b) y)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    let J := Icc a b
    let K := Icc (F a) (F b)
    let g := f ∘ Function.invFunOn F J
    derivWithin g K (F x) = hatDerivative H J f x ∧
    iteratedDerivWithin 2 g K (F x) = hatDerivative H J (hatDerivative H J f) x ∧
    iteratedDerivWithin 3 g K (F x) =
      hatDerivative H J (hatDerivative H J (hatDerivative H J f)) x := by
  intro J K g
  have hd := rrF1ChDef_subintervalDiffeomorphism hab 2 hH hF
  have hg : ContDiffOn ℝ 3 g K := hf.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hg₁ : ContDiffOn ℝ 2 (derivWithin g K) K :=
    hg.derivWithin hd.uniqueDiffOn' (by norm_num)
  have hValue : ∀ y ∈ J, g (F y) = f y := fun y hy => congrArg f (hd.leftInvOn hy)
  have hFirst : ∀ y ∈ J, derivWithin g K (F y) = hatDerivative H J f y := by
    intro y hy
    exact rrF1ChDef_subintervalPullbackFirst hab hy (hF y hy) hd.mapsTo
      (hg.differentiableOn (by norm_num) _ (hd.mapsTo hy)) hValue
  refine ⟨hFirst x hx, ?_, ?_⟩
  · simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
      rrF1ChDef_subintervalPullbackFirst hab hx (hF x hx) hd.mapsTo
        (hg₁.differentiableOn (by norm_num) _ (hd.mapsTo hx)) hFirst
  · rw [rrF1ChDef_third (uniqueDiffOn_Icc hab) hH hf hx]
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
      (rrF1ChDef_subintervalThird hab hH hF hf hx).2


/-- RR-64-B2 and RR-F1-CH (RR-F1-DOWNSTREAM, T5). The fourth radial
jet on each smooth outgoing side transforms with the exact logarithmic
Jacobian corrections, including the third derivative of the anomaly. -/
theorem rr64b2_normalizedFourthRadiusJet {H F r : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b)
    (hH : ContDiffOn ℝ 3 H (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (Real.exp (H y)) (Icc a b) y)
    (hr : ContDiffOn ℝ 4 r (Icc a b)) :
    let J := Icc a b
    let K := Icc (F a) (F b)
    let g := r ∘ Function.invFunOn F J
    let h₁ := derivWithin H J x
    let h₂ := iteratedDerivWithin 2 H J x
    let h₃ := iteratedDerivWithin 3 H J x
    iteratedDerivWithin 4 g K (F x) =
      Real.exp (-4*H x) * (iteratedDerivWithin 4 r J x -
        6*h₁*iteratedDerivWithin 3 r J x +
        (11*h₁^2-4*h₂)*iteratedDerivWithin 2 r J x +
        (-6*h₁^3+7*h₁*h₂-h₃)*derivWithin r J x) := by
  intro J K g h₁ h₂ h₃
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  have hd := rrF1ChDef_subintervalDiffeomorphism hab 3 hH hF
  have hg : ContDiffOn ℝ 4 g K := hr.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hg₃ := hg.differentiableOn_iteratedDerivWithin (m := 3) (by norm_num) hd.uniqueDiffOn'
  let H₁ := derivWithin H J
  let H₂ := iteratedDerivWithin 2 H J
  let R₁ := derivWithin r J
  let R₂ := iteratedDerivWithin 2 r J
  let R₃ := iteratedDerivWithin 3 r J
  let B := fun y => R₃ y-3*H₁ y*R₂ y+(2*H₁ y^2-H₂ y)*R₁ y
  let P := fun y => Real.exp (-3*H y)*B y
  have hP : ∀ y ∈ J, iteratedDerivWithin 3 g K (F y) = P y :=
    fun y hy => (rrF1ChDef_subintervalThird hab (hH.of_le (by norm_num))
      hF (hr.of_le (by norm_num)) hy).2
  have hpull := rrF1ChDef_subintervalPullbackFirst hab hx (hF x hx) hd.mapsTo
    (hg₃ (F x) (hd.mapsTo hx)) hP
  change derivWithin (iteratedDerivWithin 3 g K) K (F x) = hatDerivative H J P x at hpull
  rw [← iteratedDerivWithin_succ (n := 3)] at hpull
  have derivJet {f : ℝ → ℝ} {j : ℕ} {k : WithTop ℕ∞} (hf : ContDiffOn ℝ k f J)
      (hj : (j : WithTop ℕ∞) < k) :
      HasDerivWithinAt (iteratedDerivWithin j f J) (iteratedDerivWithin (j+1) f J x) J x := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin hj hJ x hx).hasDerivWithinAt
  have dH := (hH.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have dH₁ : HasDerivWithinAt H₁ (H₂ x) J x := by
    simpa only [H₁,H₂,iteratedDerivWithin_one] using derivJet (j := 1) hH (by norm_num)
  have dH₂ : HasDerivWithinAt H₂ (h₃) J x := derivJet (j := 2) hH (by norm_num)
  have dR₁ : HasDerivWithinAt R₁ (R₂ x) J x := by
    simpa only [R₁,R₂,iteratedDerivWithin_one] using derivJet (j := 1) hr (by norm_num)
  have dR₂ : HasDerivWithinAt R₂ (R₃ x) J x := derivJet (j := 2) hr (by norm_num)
  have dR₃ := derivJet (j := 3) hr (by norm_num)
  have dB := (dR₃.sub ((dH₁.const_mul 3).mul dR₂)).add
    ((((dH₁.pow 2).const_mul 2).sub dH₂).mul dR₁)
  have dP := ((dH.const_mul (-3)).exp.mul dB).derivWithin (hJ x hx)
  change derivWithin P J x = _ at dP
  rw [hpull,hatDerivative,dP]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, H₁,H₂,R₁,R₂,R₃,h₁,h₂]
  rw [show -4*H x = -H x+(-3)*H x by ring, Real.exp_add]
  ring


/-- RR-F1-T2 (RR-F1-DOWNSTREAM, L.173–182). The three lapse estimates
on a smooth matching fibre in the normalized chart carry the exact
Jacobian factor on the Garfinkle term and the common curve weight on
the two lower orders. The original third-jet remainder is one power
smaller than the leading term. -/
theorem rrF1T2_normalizedLapseCurveWeights {H F L : ℝ → ℝ} {a b V X c m A B : ℝ}
    (hab : a < b) (hV : V ∈ Icc a b)
    (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (Real.exp (H y)) (Icc a b) y)
    (hL : ContDiffOn ℝ 3 L (Icc a b))
    (hX : 0 < X) (hX₁ : X ≤ 1) (hW : 0 < |V|) (hW₁ : |V| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH₀ : |H V| ≤ Real.log 2)
    (hH₁ : |derivWithin H (Icc a b) V| ≤ B)
    (hH₂ : |iteratedDerivWithin 2 H (Icc a b) V| ≤ B / |V|) :
    let J := Icc a b
    let K := Icc (F a) (F b)
    let Lhat := L ∘ Function.invFunOn F J
    let G := 4*c^2*iteratedDerivWithin 3
      (fun y => Real.log (1+|y|^m*X^(-1/2:ℝ))) J V
    |derivWithin L J V| ≤ A*X^(-1/2:ℝ)*|V|^(m-1) →
    |iteratedDerivWithin 2 L J V| ≤ A*X^(-1/2:ℝ)*|V|^(m-2) →
    |iteratedDerivWithin 3 L J V-G| ≤ A*|V|^(m-2) →
    |derivWithin Lhat K (F V)| ≤ 2*A*X^(-1/2:ℝ)*|V|^(m-1) ∧
    iteratedDerivWithin 2 Lhat K (F V) =
      Real.exp (-2*H V)*(iteratedDerivWithin 2 L J V-
        derivWithin H J V*derivWithin L J V) ∧
    |iteratedDerivWithin 2 Lhat K (F V)| ≤ 4*(1+B)*A*X^(-1/2:ℝ)*|V|^(m-2) ∧
    |iteratedDerivWithin 3 Lhat K (F V)-Real.exp (-3*H V)*G| ≤
      8*(1+4*B+2*B^2)*A*X^(-1/2:ℝ)*|V|^(m-2) := by
  intro J K Lhat G h₁ h₂ h₃
  have hXinv : 1 ≤ X^(-1/2:ℝ) := by
    rw [← Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by norm_num)
  have h₃' : |iteratedDerivWithin 3 L J V-G| ≤ A*X^(-1/2:ℝ)*|V|^(m-2) :=
    h₃.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA hXinv) (Real.rpow_nonneg hW.le _))
  have hTransfer := rrF1T2_curveLapseTransfer (uniqueDiffOn_Icc hab) hH hL hV
    hW hW₁ (by positivity : 0 ≤ A*X^(-1/2:ℝ)) hB hH₀ hH₁
    (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hH₂)
    h₁ (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using h₂)
    (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using h₃')
  have hJets := rrF1T2_normalizedJetPullback hab hV hH hF hL
  rw [hJets.1,hJets.2.1,hJets.2.2]
  refine ⟨hTransfer.1.trans_eq (by ring),?_,
    hTransfer.2.1.trans_eq (by ring),hTransfer.2.2.trans_eq (by ring)⟩
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
    rrF1ChDef_second (uniqueDiffOn_Icc hab) (hH.of_le (by norm_num))
      (hL.of_le (by norm_num)) hV

end CriticalCollapse.RrChainC
