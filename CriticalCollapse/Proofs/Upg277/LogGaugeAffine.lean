module

public import CriticalCollapse.Proofs.Upg277.ScheduledLogGauge

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), additive lapse affine arithmetic
(619–622): the full displayed log-gauge bound is
linear in old and far fourth-radius sizes, with its coefficient fixed
solely by the low chart data, exponent and eta. -/
theorem c3Upg_logGauge_numeric_affine (c H eta α : ℝ)
    (hc : 0 < c) (hH : 0 ≤ H) (hη : 0 < eta) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
        (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
      let Z := 2*(2*H/eta+F*(8*eta)^(α-1/2))
      let B := 2*H
      c⁻¹*(2*F)+(4*B*Z*c⁻¹^2+3*B^2*c⁻¹^2+
        12*B^3*c⁻¹^3+6*B^4*c⁻¹^4)*(8*eta)^(1-(α-1/2)) ≤ A*(1+T+Q) := by
  let v := (8*eta)^(α-1/2)
  let z := (2/eta)^(α-1/2)
  let w := (8*eta)^(1-(α-1/2))
  let B := 2*H
  let F0 := 32+2*z*(4*H/eta+16*v)
  let Z0 := 2*(2*H/eta+F0*v)
  let C0 := (3*B^2*c⁻¹^2+12*B^3*c⁻¹^3+6*B^4*c⁻¹^4)*w
  let A := c⁻¹*(2*F0)+(4*B*c⁻¹^2*w)*Z0+C0
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF0 : 0 ≤ F0 := by dsimp [F0]; positivity
  have hZ0 : 0 ≤ Z0 := by dsimp [Z0]; positivity
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro T Q hT hQ
  dsimp only
  let E := 1+T+Q
  let F := 2*max (16*T) (16*Q)+2*z*(4*H/eta+(16*T+16*Q)*v)
  let Z := 2*(2*H/eta+F*v)
  have hE : 1 ≤ E := by dsimp [E]; linarith
  have hm : max (16*T) (16*Q) ≤ 16*E := by
    apply max_le <;> dsimp [E] <;> linarith
  have h0 : 4*H/eta ≤ (4*H/eta)*E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*H/eta by positivity)
  have hFE : F ≤ F0*E := by
    calc F ≤ 2*(16*E)+2*z*((4*H/eta)*E+(16*E)*v) := by dsimp [F]; gcongr; dsimp [E]; linarith
      _ = F0*E := by dsimp [F0]; ring
  have h1 : 2*H/eta ≤ (2*H/eta)*E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*H/eta by positivity)
  have hZE : Z ≤ Z0*E := by
    calc Z ≤ 2*((2*H/eta)*E+(F0*E)*v) := by dsimp [Z]; gcongr
      _ = Z0*E := by dsimp [Z0]; ring
  have hCE : C0 ≤ C0*E := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hE hC0
  calc
    _ = c⁻¹*(2*F)+(4*B*c⁻¹^2*w)*Z+C0 := by dsimp [F,Z,B,C0,v,z,w]; ring
    _ ≤ c⁻¹*(2*(F0*E))+(4*B*c⁻¹^2*w)*(Z0*E)+C0*E := by gcongr
    _ = A*E := by dsimp [A]; ring

/-- Graph node C3-UPG(iv), uniform actual additive lapse transport
(619–622): the scheduled physical log-slope's
third Holder cap is affine in old/far radius sizes. The single low-data
coefficient precedes the fields, restart time and both high sizes. -/
theorem c3Upg_scheduledLogGauge_affine (K a L α eta C : ℝ)
    (hK : 1 ≤ K) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → Λ<0 → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY3 α R d → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 →
      ∀ T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q →
      let u := τ-eta
      let l := min a (u+2*l0)-u
      let G := fun v => 2*r (u,u+v)
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l) ∧
        holderSemi1 (α-1/2) (Icc 0 l)
          (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G (Icc 0 l) v)) (Icc 0 l)) ≤
            ENNReal.ofReal (A*(1+T+Q)) := by
  let H := a*K+K+|geometryBound K a L|+C
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hc : 0 < 2*K⁻¹ := by positivity
  obtain ⟨A,hA,hbound⟩ := c3Upg_logGauge_numeric_affine (2*K⁻¹) H eta α hc hH hη
  refine ⟨A,hA,?_⟩
  intro Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hD hv hb hTop hητ hτa hstep T Q hT hQ hOld hFar
  have hh := c3Upg_scheduledLogGauge_bound hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [hL]
  exact hbound T Q hT hQ

end CriticalCollapse.Upg277
