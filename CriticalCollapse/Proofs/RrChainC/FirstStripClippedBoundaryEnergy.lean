module

public import CriticalCollapse.Proofs.RrChainC.FirstStripBoundaryPowerTransfer
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedCurveFlux
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData EpsChainB Prio12

/-- RR-64-B1, RR64B-CLOSE §3.1. The physical matching errors of
the clipped approximation bound the two boundary energies on the
covered power strip, with the exact moving endpoints. -/
theorem rr64b1_clippedBoundaryEnergy {n c Λ eps uIn H M : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (ha : 3/4 ≤ (cEps c eps)^2)
    (ha1 : (cEps c eps)^2 < 1) (hH : 1 ≤ H) (hM : 0 ≤ M)
    {D B : Set (ℝ × ℝ)} {r φ Φ : ℝ × ℝ → ℝ} :
    let t := uEps eps
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
    let R := regionII d Λ uIn
    let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let ψ := fun q => φ (w q)-phiA d Λ θ φC (w q)
    3 ≤ m → m ≤ n → K ≤ H →
    B ⊆ S → B ⊆ D → UniqueDiffOn ℝ B → DifferentiableOn ℝ φ D → DifferentiableOn ℝ Φ R →
    EqOn Φ (phiA d Λ θ φC) {p | p.1 ∈ Icc uIn t ∧
      p.2 ∈ Icc (vCurve d Λ p.1) (vCurve d Λ t)} →
    (∀ u ∈ Icc uIn t,
      let z := (u,vCurve d Λ u)
      z ∈ B ∧ |z.2| ≤ |u| ∧
      |partialV D φ z-partialV R Φ z| ≤ M*|u|^(3/2-alphaC d)*|z.2|^(-1/2:ℝ) ∧
      |partialU D φ z-partialU R Φ z| ≤ M*|u|^(1-alphaC d)*Real.sqrt (|z.2|/|u|)) →
    let C := 2*n*M*H^n+M
    ∀ p ∈ T,
      (∫ V in VC p.1..p.2, (partialV T ψ (uC V,V))^2) ≤
        (C^2*H^(2*n+1))*|p.1|^(2+(4*m-1)/(4*m^2)) ∧
      (∫ u in p.1..uC p.2, |u|^a*(partialU T ψ (u,VC u))^2) ≤
        (C^2*n)*|p.1|^((5*m-1)/(2*m^2)) := by
  intro t d a b m β K VC uC S R θ φC T w ψ hm hmn hKH hBS hBD hB hφ hΦ hEq hRows C p hp
  have ht := uEps_neg he
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb : 0 < b := sub_pos.mpr ha1
  have hβ := (Riid288.curveC_exponents ha ha1).2.1
  have hK := (firstStripPower_coefficient_uniform hΛ ha ha1).1
  have hRight : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
    firstStripPower_eq_realFirstStrip (uIn := uIn) hΛ hd ha1 ht ▸ (image_mono hBS hp)
  have hChart (u : ℝ) : negativePowerChart b (vCurve d Λ u) = VC u := by
    have h := firstStripPower_matchingCurve (eps := eps) hΛ hd u
    rw [Eps290.vCurveEps_eq_vCurve] at h
    exact h
  have hIndex : RiiEps.squareParameter m = a := by
    unfold RiiEps.squareParameter
    change 1-1/(2*(1/(2*b))) = a
    field_simp [hb.ne']
    dsimp only [b]
    ring
  have hAlpha : RiiEps.alphaParameter m = alphaC d := by
    unfold RiiEps.alphaParameter alphaC
    rw [hIndex]
  have hPower (u : ℝ) (hu : u ∈ Icc uIn t) :
      |VC u|^(2*m) = |vCurve d Λ u| := by
    have hu0 := hu.2.trans_lt ht
    have hv0 := Riixi300.xi_vCurve_neg_of_neg hd hΛ hu0
    rw [← hChart u]
    change |-(-vCurve d Λ u)^b|^(2*m) = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv0.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hv0.le),abs_of_neg hv0,
      show b*(2*m) = 1 by dsimp only [m]; field_simp [hb.ne'],Real.rpow_one]
  let f := fun u => partialV D φ (u,vCurve d Λ u)-partialV R Φ (u,vCurve d Λ u)
  let g := fun u => partialU D φ (u,vCurve d Λ u)-partialU R Φ (u,vCurve d Λ u)
  have hDer (u : ℝ) (hu : u ∈ Icc uIn t) :
      partialU T ψ (u,VC u) = g u ∧ partialV T ψ (u,VC u) = 2*m*|VC u|^(2*m-1)*f u := by
    have h := rr64b1_boundaryPowerTransfer hΛ he hd ha1 hBS hBD hB hφ hΦ hEq u (hRows u hu).1
    convert h using 1 <;> rw [hChart u]
  obtain ⟨s,⟨hs,hsV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hRight
  change VC s = p.2 at hsV
  have hs' : uC p.2 = s := strip2B_realFirstStripMatchingTime hK hβ (hs.2.trans_lt ht) hsV
  have hBound := rr64A_closedCurveEnergy hm hmn hK hKH hH hs.1 (hs.2.trans_lt ht)
    hM (V := p.2) (f := f) (g := g)
  dsimp only at hBound
  rw [hIndex,hAlpha] at hBound
  obtain ⟨hOut,hIn⟩ := hBound hRight.2.2.1 hsV.ge (fun u hu => by
    have hul : u ∈ Icc uIn t := ⟨hRight.1.trans hu.1,hu.2.trans hs.2⟩
    obtain ⟨_,hY,hV,hU⟩ := hRows u hul
    change |f u| ≤ _ at hV
    change |g u| ≤ _ at hU
    have hRatio : Real.sqrt (|vCurve d Λ u|/|u|) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (div_le_one_of_le₀ hY (abs_nonneg u))
    have hPow := hPower u hul
    change |f u| ≤ M*|u|^(3/2-alphaC d)*(|VC u|^(2*m))^(-1/2:ℝ) ∧ _
    rw [hPow]
    exact ⟨hV,hU.trans (mul_le_of_le_one_right (by positivity) hRatio)⟩)
  refine ⟨?_,?_⟩
  · refine le_trans (le_of_eq ?_) hOut
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hRight.2.2.1] at hV
    obtain ⟨u,⟨hu,huV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ
      (p := (p.1,V)) ⟨hRight.1,hRight.2.1,hV.1,hV.2.trans hRight.2.2.2⟩
    change VC u = V at huV
    have hTime : uC V = u := strip2B_realFirstStripMatchingTime hK hβ (hu.2.trans_lt ht) huV
    have h := (hDer u ⟨hRight.1.trans hu.1,hu.2⟩).2
    rw [huV] at h
    change (partialV T ψ (uC V,V))^2 = (2*m*|V|^(2*m-1)*f (uC V))^2
    rw [hTime,h]
  · rw [hs']
    refine le_trans (le_of_eq ?_) hIn
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    change |u|^a*(partialU T ψ (u,VC u))^2 = |u|^a*(g u)^2
    rw [(hDer u ⟨hRight.1.trans hu.1,hu.2.trans hs.2⟩).1]

end CriticalCollapse.RrChainC
