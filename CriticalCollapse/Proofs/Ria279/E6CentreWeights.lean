module

public import CriticalCollapse.Proofs.Ria279.E6Centre

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt LocRi191 Rij276

/-- Graph node C2PHI-MAIN, E6 at Gamma (C2PHI-I L376–399):
continuous weight factors on a compact triangle give the local constants
needed by the actual weighted higher centre derivative criterion. -/
theorem c2phiMain_weightedThird_centre_weights {D : Set (ℝ × ℝ)} {u v A B : ℝ}
    (huv : u < v) {r f Z W : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr0 : ∀ q ∈ centreTriangle u v, 0 ≤ r q)
    (cZ : ContinuousOn Z (centreTriangle u v)) (cW : ContinuousOn W (centreTriangle u v))
    (hbounds : ∀ q ∈ centreTriangle u v,
      |f q| ≤ A*(r q)^3*Z q ∧ |partialV D f q| ≤ A*(r q)^2*Z q ∧
        |partialV D (partialV D f) q| ≤ B*r q*W q)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u v) (hrp : r p = 0) :
    partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p = 0 := by
  have crv := (contDiffOn_partialV (n := 1) hr hD).continuousOn.mono hsub
  have crvv := (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hr hD) hD).continuousOn.mono hsub
  let G := fun q => |r q|+|partialV D r q|+|partialV D (partialV D r) q|+|Z q|+|W q|
  have cG : ContinuousOn G (centreTriangle u v) :=
    (((hr.continuousOn.mono hsub).abs.add crv.abs).add crvv.abs).add cZ.abs |>.add cW.abs
  obtain ⟨M,hM⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn cG
  let N := |M|+1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hb (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      r q ≤ N ∧ |partialV D r q| ≤ N ∧ |partialV D (partialV D r) q| ≤ N ∧ Z q ≤ N ∧ W q ≤ N := by
    have hh := hM q hq
    rw [Real.norm_eq_abs] at hh
    have hGN : G q ≤ N := (le_abs_self _).trans (hh.trans (by dsimp [N]; linarith only [le_abs_self M]))
    dsimp only [G] at hGN
    have h0 := abs_nonneg (r q)
    have h1 := abs_nonneg (partialV D r q)
    have h2 := abs_nonneg (partialV D (partialV D r) q)
    have h3 := abs_nonneg (Z q)
    have h4 := abs_nonneg (W q)
    exact ⟨by linarith only [hGN,h0,h1,h2,h3,h4,le_abs_self (r q)],
      by linarith only [hGN,h0,h1,h2,h3,h4],by linarith only [hGN,h0,h1,h2,h3,h4],
      by linarith only [hGN,h0,h1,h2,h3,h4,le_abs_self (Z q)],
      by linarith only [hGN,h0,h1,h2,h3,h4,le_abs_self (W q)]⟩
  let AA := (A+B)*N
  have hAA : 0 ≤ AA := by dsimp [AA]; positivity
  have hfab (q : ℝ × ℝ) (hqT : q ∈ centreTriangle u v) :
      |f q| ≤ AA*(r q)^3 ∧ |partialV D f q| ≤ AA*(r q)^2 ∧
        |partialV D (partialV D f) q| ≤ AA*r q := by
    have hqR := hr0 q hqT
    have hqb := hb q hqT
    obtain ⟨hf0,hfv,hfvv⟩ := hbounds q hqT
    have hm1 := mul_le_mul_of_nonneg_left hqb.2.2.2.1 (show 0 ≤ A*(r q)^3 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hqb.2.2.2.1 (show 0 ≤ A*(r q)^2 by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hqb.2.2.2.2 (show 0 ≤ B*r q by positivity)
    have hx1 : 0 ≤ B*N*(r q)^3 := by positivity
    have hx2 : 0 ≤ B*N*(r q)^2 := by positivity
    have hx3 : 0 ≤ A*N*r q := by positivity
    dsimp only [AA]
    exact ⟨by nlinarith only [hf0,hm1,hx1],by nlinarith only [hfv,hm2,hx2],
      by nlinarith only [hfvv,hm3,hx3]⟩
  exact (c2phiMain_weightedThird_centre huv hD hr hf hsub hAA hN hr0
    (fun q hq => (hb q hq).1) (fun q hq => (hb q hq).2.1)
    (fun q hq => (hb q hq).2.2.1) hfab hp hrp).2

end CriticalCollapse.Ria279
