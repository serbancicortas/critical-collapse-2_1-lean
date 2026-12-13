module

public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.Ren227.Taylor
public import CriticalCollapse.Proofs.RrChainC.FirstStripSecondScalar
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set DoubleNull

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2 and (4.1)–(4.2)).
The two-dimensional within-domain jets on the strip agree at the
matching point with the jets from a nondegenerate outgoing Region I
fibre when both fields come from the same corrected development. -/
theorem rr64b2Sides_matchingFibreJet {D S : Set (ℝ × ℝ)} {J : Set ℝ}
    {f g : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {b v : ℝ} {k j : ℕ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hJ : UniqueDiffOn ℝ J) (hmap : MapsTo (fun t => (b,t)) J D)
    (hf : ContDiffOn ℝ k f D) (hg : EqOn g f S)
    (hF : EqOn F (fun t => f (b,t)) J)
    (hj : j ≤ k) (hv : v ∈ J) (hp : (b,v) ∈ S) :
    ((partialV S)^[j] g) (b,v) = iteratedDerivWithin j F J v := by
  rw [iteratedDerivWithin_congr hF hv,
    P66ExtA.sourceSlice_partialV_jets hD hJ hmap hf j hj v hv,
    ← Ren227.iterate_partialV_subset hSD hS hD hf hj hp]
  exact Calc.iterate_partialV_congr j hg hp

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §4.2). The corrected
matching radius and scalar jet bounds give the derivative of the
radius-weighted scalar flux at the endpoint. -/
theorem rr64b2Sides_weightedScalarEndpoint {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {T W m B K : ℝ}
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hr : ContDiffOn ℝ 1 r D)
    (hφ : ContDiffOn ℝ 2 φ D) (hT : 0 < T) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hr₀ : T/4 ≤ r p)
    (hCurve : W^m ≤ K*T)
    (hr₁ : |partialV D r p| ≤ B*W^(2*m-1))
    (hφ₁ : Real.sqrt (r p)*|partialV D φ p| ≤ B*W^(m-1))
    (hφ₂ : Real.sqrt (r p)*|partialV D (partialV D φ) p| ≤ B*W^(m-2)) :
    |partialV D (fun q => Real.sqrt (r q)*partialV D φ q) p| ≤
      (B+2*B^2*K)*W^(m-2) := by
  have hrp : 0 < r p := by linarith
  have hsqrt := (hr.differentiableOn (by norm_num) p hp).hasFDerivWithinAt.sqrt hrp.ne'
  have hsqrtV : partialV D (fun q => Real.sqrt (r q)) p =
      partialV D r p/(2*Real.sqrt (r p)) := by
    rw [partialV_eq_of_hasFDerivWithinAt hsqrt (hD p hp)]
    simp [partialV, div_eq_mul_inv, mul_comm]
  rw [partialV_mul (hD p hp) hsqrt.differentiableWithinAt
    (differentiableWithinAt_partialV hφ hD hp), hsqrtV]
  have hcoef : |partialV D r p|/(2*r p) ≤ (2*B)*W^(2*m-1)/T := by
    calc
      _ ≤ (B*W^(2*m-1))/(2*r p) := div_le_div_of_nonneg_right hr₁ (by positivity)
      _ = (2*B*W^(2*m-1))/(4*r p) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT (by linarith)
  have heq : |partialV D r p/(2*Real.sqrt (r p))*partialV D φ p| =
      (|partialV D r p|/(2*r p))*(Real.sqrt (r p)*|partialV D φ p|) := by
    have hsq := Real.sq_sqrt hrp.le
    rw [abs_mul,abs_div,abs_of_pos (show 0 < 2*Real.sqrt (r p) by positivity)]
    field_simp [hrp.ne', (Real.sqrt_pos.2 hrp).ne']
    linear_combination -(abs (partialV D r p)) * (abs (partialV D φ p)) * hsq
  have hRatio : W^(2*m)/T ≤ K := by
    apply (div_le_iff₀ hT).2
    exact (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith : m ≤ 2*m)).trans hCurve
  have hProd : |partialV D r p/(2*Real.sqrt (r p))*partialV D φ p| ≤ (2*B^2*K)*W^(m-2) := by
    rw [heq]
    calc
      _ ≤ (2*B*W^(2*m-1)/T)*(B*W^(m-1)) := mul_le_mul hcoef hφ₁ (by positivity) (by positivity)
      _ = (2*B^2)*W^(m-2)*(W^(2*m)/T) := by
        have H : W^(2*m-1)*W^(m-1) = W^(m-2)*W^(2*m) := by
          rw [← Real.rpow_add hW, ← Real.rpow_add hW]
          congr 1
          ring
        calc
          _ = (2*B^2)*(W^(2*m-1)*W^(m-1))/T := by ring
          _ = _ := by rw [H]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRatio (by positivity)).trans_eq (by ring)
  calc
    _ ≤ |partialV D r p/(2*Real.sqrt (r p))*partialV D φ p| +
        Real.sqrt (r p)*|partialV D (partialV D φ) p| := by
      simpa only [abs_mul (Real.sqrt (r p)),abs_of_nonneg (Real.sqrt_nonneg _)] using
        abs_add_le (partialV D r p/(2*Real.sqrt (r p))*partialV D φ p)
          (Real.sqrt (r p)*partialV D (partialV D φ) p)
    _ ≤ _ := (add_le_add hProd hφ₂).trans_eq (by ring)

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2). Agreement on an
original outgoing matching interval implies agreement throughout the
corrected fibre. The closed interval includes its upper endpoint. -/
theorem rr64b2Sides_matchingChartSlice {D : Set (ℝ × ℝ)}
    {F f : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} {b l h : ℝ}
    (hlh : l < h) (hF : ContinuousOn F (Icc l h)) (hM : StrictMonoOn F (Icc l h))
    (hMap : MapsTo (fun t => (b,F t)) (Icc l h) D)
    (hEq : EqOn f (fun t => Φ (b,F t)) (Icc l h)) :
    let I := Icc (F l) (F h)
    MapsTo (fun t => (b,t)) I D ∧
      EqOn (f ∘ Function.invFunOn F (Icc l h)) (fun t => Φ (b,t)) I := by
  intro I
  have hIm : F '' Icc l h = I := hF.image_Icc_of_monotoneOn hlh.le hM.monotoneOn
  constructor
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := hIm ▸ ht
    exact hMap hx
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := hIm ▸ ht
    change f (Function.invFunOn F (Icc l h) (F x)) = Φ (b,F x)
    rw [hM.injOn.leftInvOn_invFunOn hx]
    exact hEq hx

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §4.2). The first two
normalized matter jets give the scalar endpoint row of the fibre
integration. Every jet of the solution here is taken within the side. -/
theorem rr64b2Sides_scalarEndpointFromT2 {D S : Set (ℝ × ℝ)} {J : Set ℝ}
    {r φ : ℝ × ℝ → ℝ} {R P : ℝ → ℝ} {b x W m B K : ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hJ : UniqueDiffOn ℝ J) (hmap : MapsTo (fun v => (b,v)) J D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hEqR : EqOn R (fun v => r (b,v)) J) (hEqP : EqOn P (fun v => φ (b,v)) J)
    (hx : x ∈ J) (hp : (b,x) ∈ S) (hb : b < 0) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hCurve : W^m ≤ K*|b|)
    (hr₀ : |b|/4 ≤ r (b,x))
    (hR₁ : |derivWithin R J x| ≤ B*W^(2*m-1))
    (hP₁ : Real.sqrt (r (b,x))*|derivWithin P J x| ≤ B*W^(m-1))
    (hP₂ : Real.sqrt (r (b,x))*|iteratedDerivWithin 2 P J x| ≤ B*W^(m-2)) :
    |partialV S (fun q => Real.sqrt (r q)*partialV S φ q) (b,x)| ≤
      (B+2*B^2*K)*W^(m-2) := by
  have hR := rr64b2Sides_matchingFibreJet hD hS hSD hJ hmap hr
    (fun _ _ => rfl) hEqR (by decide : (1:ℕ) ≤ 3) hx hp
  have hP' := rr64b2Sides_matchingFibreJet hD hS hSD hJ hmap hφ
    (fun _ _ => rfl) hEqP (by decide : (1:ℕ) ≤ 3) hx hp
  have hP'' := rr64b2Sides_matchingFibreJet hD hS hSD hJ hmap hφ
    (fun _ _ => rfl) hEqP (by decide : (2:ℕ) ≤ 3) hx hp
  simp only [Function.iterate_one,iteratedDerivWithin_one] at hR hP'
  change partialV S (partialV S φ) (b,x) = _ at hP''
  apply rr64b2Sides_weightedScalarEndpoint hS hp ((hr.mono hSD).of_le (by norm_num))
    ((hφ.mono hSD).of_le (by norm_num)) (abs_pos.mpr hb.ne) hW hW₁ hm hB hr₀ hCurve
  · rwa [hR]
  · rwa [hP']
  · rwa [hP'']

end CriticalCollapse.FrontierW74
