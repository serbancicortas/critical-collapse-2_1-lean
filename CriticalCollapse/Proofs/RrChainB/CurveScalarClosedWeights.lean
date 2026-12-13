module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarClosed
public import CriticalCollapse.Proofs.RrChainB.CurveScalarResidual
public import CriticalCollapse.Proofs.RrChainB.CurveScalarErrorWeights

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- RR-64-A (B2) on the actual closed first strip. The approximate scalar
uses the Region I traces and the standing coefficient of their first-jet
bounds. Both within-domain residuals retain their matching-curve weights. -/
theorem rr64A_closedCurveScalarBounds {c L a b A Kmax : ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ}
    (hx : 3/4 ≤ c^2) (hx1 : c^2 < 1) (hL : L < 0) (hab : a < b) (hb : b < 0)
    (hA : 0 ≤ A) (hKmax : Riid288.curveK c L ≤ Kmax)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hdata : ∀ u ∈ Icc a b,
      let p := (u,vCurve c L u)
      let U := |u|
      let Y := |p.2|
      let α := alphaC c
      p ∈ D ∧ 0 < r p ∧ U ≤ 1 ∧ Y ≤ U ∧ 1/4 ≤ partialV D r p ∧
      |r p-(U-Y)/2| ≤ A*U^3 ∧
      |partialV D r p-1/2| ≤ A*U^(2-α) ∧
      |partialV D φ p-c/(Y+Real.sqrt (U*Y))| ≤ A*U^(1-α)) :
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (vCurve c L p.1) (vCurve c L b)}
    let θC := fun v => Real.sqrt (r (uCurve c L v,v))*partialV D φ (uCurve c L v,v) /
      partialV D r (uCurve c L v,v)
    let F := phiA c L θC (fun u => φ (u,vCurve c L u))
    let B := 2*A+Kmax
    let J := 4*(A+1)
    let C := 3*(B+J+B*J)*(1+A)
    UniqueDiffOn ℝ S ∧ ContDiffOn ℝ 2 F S ∧
    ∀ u ∈ Icc a b,
      let p := (u,vCurve c L u)
      let U := |u|
      let Y := |p.2|
      let α := alphaC c
      F p = φ p ∧
      |partialV D φ p-partialV S F p| ≤ C*U^(2-α)*|partialV D φ p| ∧
      |partialV D φ p-partialV S F p| ≤ C*U^(3/2-α)*Y^(-1/2:ℝ) ∧
      |partialU D φ p-partialU S F p| ≤ C*U^(1-α)*Real.sqrt (Y/U) ∧
      |partialU D φ p-partialU S F p| ≤ C*U^(1-α) := by
  intro S θC F B J C
  have hx0 : 0 < c^2 := by linarith only [hx]
  have hc := sq_pos_iff.mp hx0
  have hK := Riid288.curveK_pos c hL
  obtain ⟨hS,hF,H⟩ := rr64A_closedCurveScalar hc hx1 hL hab hb hD hr hφ
    (fun u hu => by
      obtain ⟨hp,hr,_,_,hν,_,_,_⟩ := hdata u hu
      exact ⟨hp,hr,by linarith only [hν]⟩)
  refine ⟨hS,hF,?_⟩
  intro u hu p U Y α
  have hu0 := hu.2.trans_lt hb
  have hv0 := Riixi300.xi_vCurve_neg_of_neg hc hL hu0
  have hU := abs_pos.mpr hu0.ne
  have hY := abs_pos.mpr hv0.ne
  have hYeq : Y = Riid288.curveK c L*U^(c^2+2) := by
    dsimp only [Y,p,U]
    rw [Riid288.vCurve_eq hx0,abs_neg,abs_of_nonneg (by positivity)]
  obtain ⟨_,hr0,hU1,hYU,hν,hR,hNu,hScalar⟩ := hdata u hu
  obtain ⟨hval,hdv,hdu⟩ := H u hu
  have hR' : |r p-(vCurve c L u-u)/2| ≤ A*U^3 := by
    simpa only [Y,p,U,abs_of_neg hu0,abs_of_neg hv0,
      show -u - -vCurve c L u = vCurve c L u-u by ring] using hR
  have hv := rr64A_curveScalarRelative (f := partialV D φ p) hL hu0 hU1 hx hx1.le hr0.le hν hA hK.le hYeq hR' hNu
  change partialV S F p = (Real.sqrt (r p)*partialV D φ p/partialV D r p) *
    dvRA c L p / Real.sqrt (U/2) at hdv
  rw [hdv]
  have hSmall : 0 ≤ (2*A+Riid288.curveK c L) := by positivity
  have hB : 0 ≤ B := hSmall.trans (add_le_add_right hKmax _)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hM : 0 ≤ B+J+B*J := by positivity
  have hCompare : 2*A+Riid288.curveK c L+J+(2*A+Riid288.curveK c L)*J ≤ B+J+B*J := by
    dsimp only [B]
    gcongr
  have hv' : |partialV D φ p - (Real.sqrt (r p)*partialV D φ p/partialV D r p) *
      dvRA c L p / Real.sqrt (U/2)| ≤ (B+J+B*J)*U^(2-α)*|partialV D φ p| :=
    hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCompare (by positivity)) (abs_nonneg _))
  have hAbs : |c| ≤ 1 := (sq_le_sq₀ (abs_nonneg c) zero_le_one).mp (by rw [sq_abs]; linarith only [hx1])
  have hspeed := Rii283.vCurve_speed_normalized hc hL hu0
  change partialV S F p = (Real.sqrt (r p)*partialV D φ p/partialV D r p) *
    dvRA c L p / Real.sqrt (U/2) at hdv
  change partialU D φ p-partialU S F p =
    -(Riid288.curveK c L*(c^2+2)*U^(c^2+1)) * (partialV D φ p-partialV S F p) at hdu
  rw [hdv] at hdu
  obtain ⟨hvo,hui,hui'⟩ := rr64A_curveScalarErrorWeights hU hU1 hY hYU hAbs hx1.le hA hM
    hScalar hv' hdu (by positivity) hspeed
  have hCout : (B+J+B*J)*(1+A) ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hM (show 0 ≤ 1+A by positivity)]
  have hCrel : B+J+B*J ≤ C := by
    exact (le_mul_of_one_le_right hM (by linarith only [hA])).trans hCout
  exact ⟨hval,hv'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrel (by positivity)) (abs_nonneg _)),
    hvo.trans (by gcongr),hui,hui'⟩

end CriticalCollapse.RrChainB
