module

public import CriticalCollapse.Proofs.P66ExtB.PowerJacobian
public import CriticalCollapse.Proofs.P66ExtB.IntegrandBounds
public import CriticalCollapse.Proofs.P66ExtB.BackgroundLogGamma

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2): all J0/J2/J3/J4/W conclusions
for the actual lapse/radial-slope power-integral coordinate, from the
background regularity, H8/H10/H12 rows and B0-EXTPOS lower slope. The
constant A is fixed before the cone, width and epsilon instance. -/
theorem actualCoordinate_jacobian {A : ℝ} (hA : 1 ≤ A)
    {a b ε q U : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hU : U = (2 : ℝ)^(-1/ε)) {Ω r : ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 3 Ω (Icc a b)) (hr : ContDiffOn ℝ 4 r (Icc a b))
    (hΩpos : ∀ v ∈ Icc a b, 0 < Ω v)
    (hrpos : ∀ v ∈ Icc a b, 0 < derivWithin r (Icc a b) v)
    (hBackgroundRows : ∀ v ∈ Icc 0 b,
      U^q/A ≤ Ω v ∧ Ω v ≤ A*U^q ∧
      derivWithin r (Icc a b) v ≤ A*U^(q+2) ∧
      |iteratedDerivWithin 2 r (Icc a b) v| ≤ A*U^(2*(q+1)+1) ∧
      |iteratedDerivWithin 3 r (Icc a b) v| ≤ A*U^(3*(q+1)+1) ∧
      |derivWithin (fun v => Real.log (Ω v)) (Icc a b) v| ≤ A*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (Ω v)) (Icc a b) v| ≤ A*U^(2*(q+1)))
    (hLowerSlope : ∀ v ∈ Icc 0 b, U^(q+2)/A ≤ derivWithin r (Icc a b) v) :
    let S := Icc a b
    let γ := fun v => Ω v / derivWithin r S v
    let s := ε*(2-ε)
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^s
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F S
    let l := fun v => Real.log (γ v)
    let κ := 128*A^2
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V J ∧
      (κ⁻¹*b ≤ F b ∧ F b ≤ κ*b) ∧
      MapsTo V (Icc 0 (F b)) (Icc 0 b) ∧
      ∀ w ∈ Icc 0 (F b),
        κ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ derivWithin V J w ∧ derivWithin V J w ≤ κ ∧
        iteratedDerivWithin 2 V J w = s*(derivWithin V J w)^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V J w| ≤ 4*ε*κ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V J w = s*(derivWithin V J w)^3*
          (2*s*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V J w| ≤ 22*ε*κ^3*A^4*U^(2*(q+1)) := by
  have hA0 : 0 < A := by linarith
  have hU0 : 0 < U := by rw [hU]; positivity
  let S := Icc a b
  let γ := fun v => Ω v / derivWithin r S v
  let ω := fun v => Real.log (Ω v)
  let l := fun v => ω v - Real.log (derivWithin r S v)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (ha.trans_lt hb)
  have hω : ContDiffOn ℝ 3 ω S := hΩ.log (fun v hv => (hΩpos v hv).ne')
  have hγ : ContDiffOn ℝ 3 γ S := hΩ.div
    (hr.derivWithin hS (by norm_num)) (fun v hv => (hrpos v hv).ne')
  have hγpos (v : ℝ) (hv : v ∈ S) : 0 < γ v := div_pos (hΩpos v hv) (hrpos v hv)
  have hBase (v : ℝ) (hv : v ∈ Icc 0 b) :
      (2/A^2)*U^(q+2) ≤ 2*U^q/γ v ∧ 2*U^q/γ v ≤ (2*A^2)*U^(q+2) := by
    obtain ⟨hΩl,hΩu,hru,_,_,_,_⟩ := hBackgroundRows v hv
    exact coordinateIntegrand_base_bounds hA0 hU0 hΩl hΩu (hLowerSlope v hv) hru
  obtain ⟨_,hDerivs⟩ := backgroundLogGamma_derivatives hS hr hω hrpos
  have heq : EqOn (fun v => Real.log (γ v)) l S := by
    intro v hv
    exact Real.log_div (hΩpos v hv).ne' (hrpos v hv).ne'
  have hPower (j : ℕ) : U^((j : ℝ)*(q+1)+1) = U*(U^(q+1))^j := by
    rw [Real.rpow_add hU0, mul_comm (j : ℝ) (q+1),
      Real.rpow_mul_natCast hU0.le, Real.rpow_one, mul_comm]
  have hTwo : U^(2*(q+1)) = (U^(q+1))^2 := by
    rw [mul_comm (2 : ℝ) (q+1), Real.rpow_mul hU0.le, Real.rpow_two]
  have hOne : U^(q+2) = U*U^(q+1) := by
    rw [show q+2 = 1+(q+1) by ring, Real.rpow_add hU0, Real.rpow_one]
  have hLog (v : ℝ) (hv : v ∈ Icc 0 b) :
      |derivWithin (fun v => Real.log (γ v)) S v| ≤ 2*A^2*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (γ v)) S v| ≤ 3*A^4*U^(2*(q+1)) := by
    obtain ⟨_,_,_,hr₂,hr₃,hω₁,hω₂⟩ := hBackgroundRows v hv
    have hvS : v ∈ S := ⟨ha.trans hv.1,hv.2⟩
    have hlo : U*U^(q+1)/A ≤ derivWithin r S v := by
      simpa only [hOne] using hLowerSlope v hv
    have hr₂' : |iteratedDerivWithin 2 r S v| ≤ A*U*(U^(q+1))^2 := by
      have hp : U^(2*(q+1)+1) = U*(U^(q+1))^2 := by
        simpa only [Nat.cast_ofNat] using hPower 2
      simpa only [hp, mul_assoc] using hr₂
    have hr₃' : |iteratedDerivWithin 3 r S v| ≤ A*U*(U^(q+1))^3 := by
      have hp : U^(3*(q+1)+1) = U*(U^(q+1))^3 := by
        simpa only [Nat.cast_ofNat] using hPower 3
      simpa only [hp, mul_assoc] using hr₃
    have hω₂' : |iteratedDerivWithin 2 ω S v| ≤ A*(U^(q+1))^2 := by
      simpa only [hTwo] using hω₂
    have hbds := backgroundLogGamma_bounds hA hU0
      (Real.rpow_pos_of_pos hU0 (q+1)) hlo hr₂' hr₃' hω₁ hω₂'
    rw [derivWithin_congr heq (heq hvS), iteratedDerivWithin_congr heq hvS,
      (hDerivs v hvS).1, (hDerivs v hvS).2, hTwo]
    exact hbds
  exact powerCoordinate_jacobian ha hb hε hε1 hq hq1 hA hU hγ hγpos hBase hLog

end CriticalCollapse.P66ExtB
