module

public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyJets

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- RR-64-A (C), real-index chain rule on the negative outgoing range.
The three identities use actual within-interval derivatives. -/
theorem rr64A_curvePowerJets {a b A B m : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hAB : A < B) (hB : B < 0)
    (hmap : MapsTo (outgoingPowerInverse m) (Icc A B) (Icc a b))
    (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    let I := Icc a b
    let J := Icc A B
    let v := outgoingPowerInverse m
    let f1 := derivWithin f I
    let f2 := derivWithin f1 I
    let f3 := derivWithin f2 I
    ∀ V ∈ J,
      let Y := -V
      let j1 := 2*m*Y^(2*m-1)
      let j2 := -(2*m)*(2*m-1)*Y^(2*m-2)
      let j3 := 2*m*(2*m-1)*(2*m-2)*Y^(2*m-3)
      derivWithin (f ∘ v) J V = j1*f1 (v V) ∧
      iteratedDerivWithin 2 (f ∘ v) J V = j2*f1 (v V)+j1^2*f2 (v V) ∧
      iteratedDerivWithin 3 (f ∘ v) J V =
        j3*f1 (v V)+3*j1*j2*f2 (v V)+j1^3*f3 (v V) := by
  intro I J v f1 f2 f3
  have hf1 : ContDiffOn ℝ 2 f1 I := hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hf2 : ContDiffOn ℝ 1 f2 I := hf1.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have Hf1 : ∀ x ∈ I, HasDerivWithinAt f (f1 x) I x :=
    fun x hx => (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have Hf2 : ∀ x ∈ I, HasDerivWithinAt f1 (f2 x) I x :=
    fun x hx => (hf1.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have Hf3 : ∀ x ∈ I, HasDerivWithinAt f2 (f3 x) I x :=
    fun x hx => (hf2.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  let j := fun V : ℝ => 2*m*(-V)^(2*m-1)
  let k := fun V : ℝ => -(2*m)*(2*m-1)*(-V)^(2*m-2)
  have H := rrF1ChDef_powerAnomalyDerivatives hAB hB hmap
    (fun x hx => ⟨Hf1 x hx,Hf2 x hx⟩)
  have hSecond : EqOn (iteratedDerivWithin 2 (f ∘ v) J)
      (fun V => k V*f1 (v V)+(j V)^2*f2 (v V)) J :=
    fun V hV => (H V hV).2
  intro V hV Y j1 j2 j3
  refine ⟨(H V hV).1,(H V hV).2,?_⟩
  have hV0 : V < 0 := hV.2.trans_lt hB
  obtain ⟨hv,hj⟩ := rrF1ChDef_powerInverseJets (m := m) hV0
  have hk : HasDerivAt k j3 V := by
    have h := (((hasDerivAt_id V).neg.rpow_const (p := 2*m-2)
      (Or.inl (neg_pos.mpr hV0).ne')).const_mul (-(2*m)*(2*m-1)))
    have he : 2*m-2-1 = 2*m-3 := by ring
    change HasDerivAt k (-(2*m)*(2*m-1)*(-1*(2*m-2)*(-V)^(2*m-2-1))) V at h
    rw [he] at h
    convert h using 1
    dsimp only [j3,Y]
    ring
  have hDf1 := (Hf2 _ (hmap hV)).comp V hv.hasDerivWithinAt hmap
  have hDf2 := (Hf3 _ (hmap hV)).comp V hv.hasDerivWithinAt hmap
  have h3 := (hk.hasDerivWithinAt.mul hDf1).add
    ((hj.hasDerivWithinAt.pow 2).mul hDf2)
  have hvalue := h3.derivWithin (uniqueDiffOn_Icc hAB V hV)
  change derivWithin (fun V => k V*f1 (v V)+(j V)^2*f2 (v V)) J V =
    j3*f1 (v V)+k V*(f2 (v V)*j V)+
      (2*(j V)^1*k V*f2 (v V)+(j V)^2*(f3 (v V)*j V)) at hvalue
  rw [show (3:ℕ) = 2+1 by rfl,iteratedDerivWithin_succ,
    derivWithin_congr hSecond (hSecond hV),hvalue]
  change _ = j3*f1 (v V)+3*j V*k V*f2 (v V)+(j V)^3*f3 (v V)
  ring

end CriticalCollapse.RrChainB
