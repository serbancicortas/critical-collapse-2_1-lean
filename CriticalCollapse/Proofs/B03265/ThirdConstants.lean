module

public import CriticalCollapse.Proofs.Rho260.C3Constants
public import CriticalCollapse.Proofs.Rho260.C3Width

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho254 Rho260 ReadyD179 C3xCont212

/-- C_Y³(1/4,H3(K)), where H3(K)=1+M_K,
,489-490. -/
noncomputable def thirdCompositionConstant (Λ α M : ℝ) : ℝ :=
  16*((1/4:ℝ)^6)⁻¹*(1+(1+bigM2 Λ (Inv216.ballRadius α (cE*M))))^3

/-- The prescribed affine third-order trace radius K3,
,485,492. -/
noncomputable def thirdRadius (Λ α M M3 : ℝ) : ℝ :=
  2*c3Ab3CA α*thirdCompositionConstant Λ α M*cE*M3+1

/-- Graph node C3-CT-MAIN/route-banach, constants
: the Abel constant is at least four. -/
theorem thirdAbelConstant_ge_four {α : ℝ} (hα : 1/2 < α ∧ α < 1) :
    4 ≤ c3Ab3CA α := by
  have hc1 := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hb : 0 < α-1/2 := by linarith [hα.1]
  have hm := Ab3H.c3Ab3CM_nonneg hα
  have hca : 0 ≤ LegendreK.c3Ab3Ca α := by unfold LegendreK.c3Ab3Ca; positivity
  have ha : 0 ≤ Flat.gtCtAb2Ca α := by unfold Flat.gtCtAb2Ca; positivity
  unfold c3Ab3CA
  linarith

/-- Graph node C3-CT-MAIN/route-banach, constants
: the composition constant is at least one. -/
theorem thirdCompositionConstant_ge_one (Λ α M : ℝ) :
    1 ≤ thirdCompositionConstant Λ α M := by
  have hM : 0 ≤ bigM2 Λ (Inv216.ballRadius α (cE*M)) := by unfold bigM2; positivity
  unfold thirdCompositionConstant
  norm_num
  nlinarith [sq_nonneg (bigM2 Λ (Inv216.ballRadius α (cE*M))),
    pow_nonneg hM 3]

/-- Graph node C3-CT-MAIN/route-banach, constants
: K3 is at least one and dominates the
extended datum's third-order norm bound. -/
theorem thirdRadius_bounds {Λ α M M3 : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hM3 : 0 ≤ M3) : 1 ≤ thirdRadius Λ α M M3 ∧ cE*M3 ≤ thirdRadius Λ α M M3 := by
  have hA := thirdAbelConstant_ge_four hα
  have hY := thirdCompositionConstant_ge_one Λ α M
  have hE : 0 ≤ cE*M3 := mul_nonneg (by norm_num [cE]) hM3
  have hprod : 1 ≤ 2*c3Ab3CA α*thirdCompositionConstant Λ α M := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hprod hE
  unfold thirdRadius
  constructor <;> nlinarith

/-- Graph node C3-CT-MAIN/route-banach, affine constants
(341-343,492): the source top bounds increase with
the two nonnegative lower-order data sizes. -/
theorem thirdConstants_mono {Λ α κ η K q s : ℝ} (hα : α < 1)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ K) (hη0 : 0 ≤ η) (hη : η ≤ K)
    (hq : 0 ≤ q) (hs : 0 ≤ s) :
    tThreeStar Λ α κ η q s ≤ tThreeStar Λ α K K q s ∧
    cSN3 Λ α κ η q s ≤ cSN3 Λ α K K q s := by
  have hK0 := hκ0.trans hκ
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hL : bigL2 Λ κ ≤ bigL2 Λ K := by
    unfold bigL2 bigM2
    gcongr
  have hL0 : 0 ≤ bigL2 Λ κ := by unfold bigL2 bigM2; positivity
  have hLK0 : 0 ≤ bigL2 Λ K := hL0.trans hL
  have hl : smallL3 Λ α κ η ≤ smallL3 Λ α K K := by
    unfold smallL3 z2Star smallL2
    gcongr
  have hl0 : 0 ≤ smallL3 Λ α κ η := by
    unfold smallL3 z2Star smallL2
    positivity
  have hp : pZero α κ η ≤ pZero α K K := by
    unfold pZero
    gcongr
  have hp0 : 0 ≤ pZero α κ η := by unfold pZero; positivity
  have ht : tThreeStar Λ α κ η q s ≤ tThreeStar Λ α K K q s := by
    unfold tThreeStar
    gcongr
  have ht0 : 0 ≤ tThreeStar Λ α κ η q s := by unfold tThreeStar; positivity
  refine ⟨ht,?_⟩
  dsimp only [cSN3]
  gcongr

/-- Graph node C3-CT-MAIN/route-banach, affine constants
: simultaneous top-size
bounds R give the exact source affine majorants. -/
theorem thirdConstants_affine_bound {Λ α K q s R : ℝ} (hα : α < 1)
    (hK : 0 ≤ K) (_hq : 0 ≤ q) (hqr : q ≤ R) (_hs : 0 ≤ s) (hsr : s ≤ R) :
    tThreeStar Λ α K K q s ≤ rhoC3T0 Λ α K+rhoC3T1 α K*R ∧
    cSN3 Λ α K K q s ≤ rhoC3S0 Λ α K+rhoC3S1 Λ α K*R := by
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have ht : tThreeStar Λ α K K q s ≤ tThreeStar Λ α K K R R := by
    unfold tThreeStar
    gcongr
  have heT : tThreeStar Λ α K K R R = rhoC3T0 Λ α K+rhoC3T1 α K*R := by
    dsimp only [rhoC3T0,rhoC3T1,tThreeStar]
    ring
  have hQ : 0 ≤ 112*bigL2 Λ K+2592*smallL3 Λ α K K^2 := by
    unfold smallL3 z2Star smallL2 bigL2 bigM2
    positivity
  have heS : cSN3 Λ α K K q s = rhoC3S0 Λ α K+
      (112*bigL2 Λ K+2592*smallL3 Λ α K K^2)*tThreeStar Λ α K K q s-
      (112*bigL2 Λ K+2592*smallL3 Λ α K K^2)*rhoC3T0 Λ α K := by
    dsimp only [rhoC3S0,rhoC3T0,cSN3]
    ring
  refine ⟨ht.trans_eq heT,?_⟩
  rw [heS]
  have h := mul_le_mul_of_nonneg_left (ht.trans_eq heT) hQ
  unfold rhoC3S1
  nlinarith

/-- Graph node C3-CT-MAIN/route-banach, absorption threshold
(492): every nonnegative
delta at most the source delta_Y satisfies the defining inequality,
including delta_Y itself. -/
theorem thirdDeltaY_bound {Λ α M δ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ rhoC3DeltaY Λ α M) :
    let K := Inv216.ballRadius α (cE*M)
    δ^(1-(α-1/2))*c3Ab3CA α *
      (rhoC3T0 Λ α K*(cE*M)+2*rhoC3S0 Λ α K+
       rhoC3T1 α K*(cE*M)+2*rhoC3S1 Λ α K) ≤ 1/2 := by
  dsimp only
  let K := Inv216.ballRadius α (cE*M)
  let C := c3Ab3CA α *
      (rhoC3T0 Λ α K*(cE*M)+2*rhoC3S0 Λ α K+
       rhoC3T1 α K*(cE*M)+2*rhoC3S1 Λ α K)
  have hp : 0 < 1-(α-1/2) := by linarith [hα.2]
  by_cases hC : 0 ≤ C
  · let S := {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ d^(1-(α-1/2))*C ≤ 1/2}
    have hc : IsClosed S := isClosed_le continuous_const continuous_id |>.inter
      ((isClosed_le continuous_id continuous_const).inter
        (isClosed_le ((Real.continuous_rpow_const hp.le).mul_const C) continuous_const))
    have hne : S.Nonempty := by
      refine ⟨0,le_rfl,zero_le_one,?_⟩
      rw [Real.zero_rpow hp.ne',zero_mul]
      norm_num
    have hbd : BddAbove S := ⟨1,fun _ h => h.2.1⟩
    have hs : sSup S ∈ S := hc.csSup_mem hne hbd
    have he : rhoC3DeltaY Λ α M = sSup S := by
      unfold rhoC3DeltaY S
      dsimp only [C,K]
      simp only [mul_assoc]
    have hm : δ^(1-(α-1/2))*C ≤ (rhoC3DeltaY Λ α M)^(1-(α-1/2))*C :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hd hp.le) hC
    rw [he] at hm
    have H := hm.trans hs.2.2
    simpa only [C,K,mul_assoc] using H
  · have h := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hδ (1-(α-1/2))) (le_of_not_ge hC)
    have H : δ^(1-(α-1/2))*C ≤ 1/2 := h.trans (by norm_num)
    simpa only [C,K,mul_assoc] using H

/-- Graph node C3-CT-MAIN/route-banach, absorption arithmetic
: the source smallness
inequality gives a strict improvement at the prescribed affine radius. -/
theorem third_invariance_arithmetic {A Y E R d c0 c1 z : ℝ}
    (hR : 1 ≤ R) (hc0 : 0 ≤ c0) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hsmall : d*A*(c0+c1) ≤ 1/2) (hradius : R=2*A*Y*E+1)
    (hz : z ≤ A*(Y*E+d*(c0+c1*R))) : z < R := by
  have hmono : c0+c1*R ≤ (c0+c1)*R := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hmono (mul_nonneg hd hA)
  have hs := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hR)
  nlinarith

end CriticalCollapse.B03265
