module

public import CriticalCollapse.Proofs.Upg277.ScheduledGaugeBound
public import CriticalCollapse.Proofs.Upg277.LogGaugeBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual additive lapse gauge term
(619–622): the scheduled physical radius gives
the third Holder cap for log of the actual normalized chart slope.
Its formula is affine in the old and far radius tracked sizes, and all
other factors use the low source data and fixed eta. -/
theorem c3Upg_scheduledLogGauge_bound {Λ R a α K C τ eta l0 T Q : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hd : MemY3 α R d) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2*R) (hK : 1 ≤ K)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a) (hstep : eta=l0/4)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hOld : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T)
    (hFar : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let l := min a (u+2*l0)-u
    let G := fun v => 2*r (u,u+v)
    let H := a*K+K+|geometryBound K a (|Λ|)|+C
    let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
      (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
    let Z := 2*(2*H/eta+F*(8*eta)^(α-1/2))
    let c := 2*K⁻¹
    let B := 2*H
    ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l) ∧
    holderSemi1 (α-1/2) (Icc 0 l)
      (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l)) ≤
      ENNReal.ofReal (c⁻¹*(2*F)+(4*B*Z*c⁻¹^2+3*B^2*c⁻¹^2+
        12*B^3*c⁻¹^3+6*B^4*c⁻¹^4)*(8*eta)^(1-(α-1/2))) := by
  dsimp only
  let u := τ-eta
  let l := min a (u+2*l0)-u
  let χ := fun v => r (u,u+v)
  let G := fun v => 2*χ v
  let H := a*K+K+|geometryBound K a (|Λ|)|+C
  let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
    (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
  let Z := 2*(2*H/eta+F*(8*eta)^(α-1/2))
  let c := 2*K⁻¹
  let B := 2*H
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : 0 < l := by
    dsimp [l,u]
    have : τ < min a (τ-eta+2*l0) := lt_min hτa (by linarith)
    linarith
  have hl8 : l ≤ 8*eta := by dsimp [l]; linarith [min_le_right a (u+2*l0)]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hchart := c3Upg_scheduledRadius_bounds hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  have hGc : ContDiffOn ℝ 4 G (Icc 0 l) := contDiffOn_const.mul hchart.1
  have hj (j : ℕ) (v : ℝ) : iteratedDerivWithin j G (Icc 0 l) v =
      2*iteratedDerivWithin j χ (Icc 0 l) v := iteratedDerivWithin_const_mul_field 2 χ
  have hcaps : ∀ v ∈ Icc 0 l, c ≤ derivWithin G (Icc 0 l) v ∧
      |iteratedDerivWithin 2 G (Icc 0 l) v| ≤ B ∧
      |iteratedDerivWithin 3 G (Icc 0 l) v| ≤ B ∧
      |iteratedDerivWithin 4 G (Icc 0 l) v| ≤ Z := by
    intro v hv
    have hh := hchart.2.2.1 v hv
    have hj1 : derivWithin G (Icc 0 l) v = 2*derivWithin χ (Icc 0 l) v := by
      simpa only [iteratedDerivWithin_one] using hj 1 v
    rw [hj1,hj 2 v,hj 3 v,hj 4 v]
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ⟨by dsimp [c]; linarith [hh.1],by dsimp [B]; linarith [hh.2.2.1],
      by dsimp [B]; linarith [hh.2.2.2.1],by dsimp [Z]; linarith [hh.2.2.2.2]⟩
  have hGH : holderSemi1 (α-1/2) (Icc 0 l) (iteratedDerivWithin 4 G (Icc 0 l)) ≤ ENNReal.ofReal (2*F) := by
    apply CextO2.holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [hj 4 x,hj 4 y,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (holder1_pairs_of_le hF hchart.2.2.2 x hx y hy) (by norm_num : (0:ℝ) ≤ 2)
  have hpositive : ∀ v ∈ Icc 0 l, derivWithin G (Icc 0 l) v ≠ 0 := fun v hv => (hc.trans_le (hcaps v hv).1).ne'
  refine ⟨(hGc.derivWithin (uniqueDiffOn_Icc hl) (by norm_num)).log hpositive,?_⟩
  apply (c3Upg_logGauge_third_holder_le (β := α-1/2) hl hc ⟨by linarith [hα.1],by linarith [hα.2]⟩
    hB hZ (by positivity) hGc hcaps hGH).trans
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl.le hl8 (by linarith [hα.2])) (by positivity)

end CriticalCollapse.Upg277
