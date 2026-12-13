module

public import CriticalCollapse.Proofs.Ria279.C2SecondAlgebra
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport
public import CriticalCollapse.Proofs.Ria279.E6Point

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull Ria279

/-- K5a away from the centre, in a form valid on a clipped domain.
The two K4 scalar weights control the differentiated wave equation
and its weighted form without using a second scalar estimate. -/
theorem r63b4_weightedScalarSecondTransport {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {U V X Z A B M J : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hp : p ∈ D) (hcl : p ∈ closure (interior D)) (hR : 0 < r p)
    (hF : DifferentiableWithinAt ℝ F D p)
    (he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => F q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D)
    (hU : 0 ≤ U) (hV : 0 < V) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hZT : Z ≤ X/V) (hsmall : (r p)^2*X ≤ 1) (hsmall' : r p*U*Z*V ≤ 1)
    (hFv : |partialV D F p| ≤ B*r p*X/V)
    (hf1 : |f p| ≤ A*(r p)^3*Z) (hf2 : |f p| ≤ A*(r p)^2*Z*V)
    (hfv : |partialV D f p| ≤ A*(r p)^2*Z)
    (hfu1 : |partialU D f p| ≤ A*(r p)^2*Z) (hfu2 : |partialU D f p| ≤ A*r p*Z*V)
    (hfuv : |partialU D (partialV D f) p| ≤ A*r p*Z)
    (hrv : |partialV D r p| ≤ 3/4) (hru : |partialU D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ M*r p*X)
    (hrvv : |partialV D (partialV D r) p| ≤ J*r p*X*U/V)
    (hruvv : |partialU D (partialV D (partialV D r)) p| ≤ J*X*U/V) :
    let H := (B+3*A+M*A+J*A)/2
    |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤
      H*Real.sqrt (r p)*X/V ∧
    |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      (H+4*A+2*M*A+3*J*A)*Real.sqrt (r p)*X/V := by
  intro H
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hS := Real.sqrt_pos.mpr hR
  have hnum := c2phiMain_secondNumerator hR.le hU hV hX hZ hA hB hM hJ
    hZT hsmall hsmall' hFv hrv hfuv hfv hfu2 hruv hrvv rfl
  have htransport :
      |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p| ≤
        H*Real.sqrt (r p)*X/V := by
    rw [c2phiMain_secondTransport hD hr hf he hp hcl hR hF,abs_div,
      abs_of_pos (show 0 < 2*Real.sqrt (r p) by exact mul_pos (by norm_num) hS)]
    apply (div_le_iff₀ (show 0 < 2*Real.sqrt (r p) by exact mul_pos (by norm_num) hS)).2
    calc
      _ ≤ (B+3*A+M*A+J*A)*r p*X/V := hnum
      _ = H*Real.sqrt (r p)*X/V*(2*Real.sqrt (r p)) := by
        dsimp [H]
        nth_rw 1 [← Real.sq_sqrt hR.le]
        ring
  exact ⟨htransport,c2phiMain_weightedThird_pointwise hD hr hf hp hR hU hV hX hZ hA hM hJ hH
    hZT hsmall hsmall' htransport hf1 hf2 hfv hfu1 hfu2 hfuv (hrv.trans (by norm_num))
    hru hruv hrvv hruvv⟩

end CriticalCollapse.RrChainA
