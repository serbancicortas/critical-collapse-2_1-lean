module

public import CriticalCollapse.Proofs.RrChainA.WeightedSecondConeBound
public import CriticalCollapse.Proofs.Ria279.C2SecondAlgebra
public import CriticalCollapse.Proofs.Ria279.C2Commute

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull Ria279

/-- K5b back-conversion on an arbitrary clipped domain. Leibniz gives
the physical second scalar bound from the weighted one. The commuted
wave equation then gives the mixed third scalar bound. -/
theorem r63b4_scalarSecondBackConversion {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {U V X Z A B C M J : ℝ}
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
    (hfu : |partialU D f p| ≤ A*r p*Z*V)
    (hfuv : |partialU D (partialV D f) p| ≤ A*r p*Z)
    (hrv : |partialV D r p| ≤ 3/4) (hru : |partialU D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ M*r p*X)
    (hrvv : |partialV D (partialV D r) p| ≤ J*r p*X*U/V)
    (hWeighted : |partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) p| ≤
      C*r p*Real.sqrt (r p)*X/V) :
    let E := C+3*A+J*A
    |partialV D (partialV D f) p| ≤ E*r p*X/V ∧
    |partialU D (partialV D (partialV D f)) p| ≤ (B+3*A+M*A+J*A+E)*X/(2*V) := by
  intro E
  let S := Real.sqrt (r p)
  have hS : 0 < S := Real.sqrt_pos.mpr hR
  have hSS : S^2 = r p := Real.sq_sqrt hR.le
  have hS4 : S^4 = (r p)^2 := by rw [show S^4 = (S^2)^2 by ring,hSS]
  have hS6 : S^6 = (r p)^3 := by rw [show S^6 = (S^2)^3 by ring,hSS]
  have hS3 : S^3 = r p*S := by rw [show S^3 = S^2*S by ring,hSS]
  let R := (partialV D r p*partialV D f p+partialV D r p*partialV D f p)/(2*S)+
    f p*(partialV D (partialV D r) p/(2*S)-
      partialV D r p*partialV D r p/(4*S^3))
  have hRest : |R| ≤ (3*A+J*A)*S^3*X/V := by
    have hh := r63b4_weightedSecondLeibnizBound (f2 := 0) hS hU hV hX hZ hA hJ hZT
      (by simpa only [hSS] using hsmall') (by simpa only [hS6] using hf1)
      (by simpa only [hS4] using hf2) (by simpa only [hS4] using hfv)
      (by rw [abs_zero]; positivity) (hrv.trans (by norm_num)) (by simpa only [hSS] using hrvv)
    simpa only [R,mul_zero,zero_add] using hh
  have hProduct := sqrtProduct_secondV hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) hp hR
  have hid : S*partialV D (partialV D f) p =
      partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) p-R := by
    rw [hProduct]
    dsimp [S,R]
    ring
  have hSecond : |partialV D (partialV D f) p| ≤ E*r p*X/V := by
    have hh := (abs_sub _ _).trans (add_le_add hWeighted hRest)
    rw [← hid,abs_mul,abs_of_pos hS,hS3] at hh
    apply (mul_le_mul_iff_right₀ hS).mp
    calc
      _ ≤ C*r p*S*X/V+(3*A+J*A)*(r p*S)*X/V := hh
      _ = _ := by dsimp only [E]; ring
  let N := partialV D F p-3*partialV D r p*partialU D (partialV D f) p-
    partialU D (partialV D r) p*partialV D f p-partialV D (partialV D r) p*partialU D f p
  have hN : |N| ≤ (B+3*A+M*A+J*A)*r p*X/V :=
    c2phiMain_secondNumerator hR.le hU hV hX hZ hA hB hM hJ
      hZT hsmall hsmall' hFv hrv hfuv hfv hfu hruv hrvv rfl
  have hw := c2phiMain_commutedWave hD hr hf he hp hcl hF
  let term := partialU D r p*partialV D (partialV D f) p
  have hv : |term| ≤ E*r p*X/V := by
    change |partialU D r p*partialV D (partialV D f) p| ≤ _
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hru hSecond (abs_nonneg _) zero_le_one
  have hx : 2*r p*partialU D (partialV D (partialV D f)) p = N-term := by
    dsimp only [N,term]
    linear_combination hw
  refine ⟨hSecond,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 2*r p by positivity)).mp
  calc
    _ = |N-term| := by
      rw [← hx,abs_mul,abs_of_pos (show 0 < 2*r p by positivity)]
    _ ≤ (B+3*A+M*A+J*A)*r p*X/V+E*r p*X/V := (abs_sub N term).trans (add_le_add hN hv)
    _ = _ := by ring

end CriticalCollapse.RrChainA
