module

public import CriticalCollapse.Proofs.RiEps.GammaLogHigherBounds
public import CriticalCollapse.Proofs.RiEps.DifferenceLogUSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): the actual
mixed logarithmic gamma difference has the registered theta^-1/(UV)
weight. The differentiated product and every scale absorption are
proved from the primitive solutions and lower numerical rows. -/
theorem gammaDifference_logMixed_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      D ⊆ closure (interior D) →
      (∀ q ∈ D, 0 < partialV D r q) → (∀ q ∈ D, 0 < partialV D rE q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s eps theta : ℝ},
      0 < U → U ≤ 1 → 0 < V → 1 ≤ X → 0 ≤ eps → 0 < theta → theta ≤ 1 →
      |rE p| ≤ 3*r p → |Lambda/2| ≤ B →
      r p*U*X^s ≤ B → U*V*X^s ≤ B → (r p)^2*X^s ≤ B →
      let G := fun q => O q/partialV D r q
      let GE := fun q => OE q/partialV D rE q
      let DL := fun q => Real.log (OE q)-Real.log (O q)
      |partialU D (partialV D DL) p| ≤ B*(eps/theta)/(U*V)*X^theta →
      |partialV D GE p-partialV D G p| ≤ B*(eps/theta)*X^s/V*X^(4*theta) →
      |GE p-G p| ≤ B*(eps/theta)*X^s*X^(4*theta) →
      |partialV D rE p| ≤ B → |partialV D G p| ≤ B*X^s/V → |G p| ≤ B*X^s →
      |rE p-r p| ≤ B*eps*(r p)^2*U →
      |partialV D rE p-partialV D r p| ≤ B*eps*(r p)^2*X^s*X^theta →
      |partialU D (partialV D (fun q => Real.log (GE q)-Real.log (G q))) p| ≤
        C*eps*theta⁻¹/(U*V)*X^(4*theta) := by
  let K := B+3*B^3+2*B^4+B^5
  let C := 1+K
  have hKC : K ≤ C := by dsimp [C]; linarith only []
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro D Lambda O r phi OE rE phiE hs he hclosure hP hPE p hp
    U V X s eps theta hU hU1 hV hX heps ht ht1 hrE hl hscale hscaleV hscaleR
    G GE DL hDL hDGv hDG hpE hGv hG hDR hDP
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  rw [(gammaDifference_logU_higher_sources hs he hclosure hP hPE hp).1]
  have H := gammaDifference_logMixed_algebra hB hU hU1 hV
    (Real.rpow_nonneg hX0.le s) (Real.one_le_rpow hX (by linarith only [ht] : 0 ≤ 4*theta))
    (Real.rpow_nonneg hX0.le theta)
    (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht] : theta ≤ 4*theta))
    heps ht ht1 hrE hl hscale hscaleV hscaleR hDL hDGv hDG hpE hGv hG hDR hDP
  calc
    _ ≤ K*(eps/theta)/(U*V)*X^(4*theta) := H
    _ ≤ C*(eps/theta)/(U*V)*X^(4*theta) := by gcongr
    _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the actual
pure second-u logarithmic gamma difference has the theta^-2/U^2
weight. This uses the centre-transported lapse difference and the
improved first-u gamma difference retaining its logarithm. -/
theorem gammaDifference_logSecondU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      D ⊆ closure (interior D) →
      (∀ q ∈ D, 0 < partialV D r q) → (∀ q ∈ D, 0 < partialV D rE q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U X s eps theta : ℝ},
      0 < U → U ≤ 1 → 1 ≤ X → 0 ≤ eps → 0 < theta → theta ≤ 1 →
      0 ≤ r p → r p ≤ U → |rE p| ≤ 3*r p → |Lambda/2| ≤ B → U^2*X^s ≤ B →
      let G := fun q => O q/partialV D r q
      let GE := fun q => OE q/partialV D rE q
      let DL := fun q => Real.log (OE q)-Real.log (O q)
      |partialU D (partialU D DL) p| ≤ B*eps/U^2*((theta⁻¹)^2*X^theta) →
      |partialU D GE p-partialU D G p| ≤ B*eps*X^s/U*(1+Real.log X) →
      |GE p-G p| ≤ B*eps*X^s*(1+Real.log X) → |partialU D rE p| ≤ B →
      |partialU D G p| ≤ B*X^s/U → |G p| ≤ B*X^s →
      |rE p-r p| ≤ B*eps*(r p)^2*U →
      |partialU D rE p-partialU D r p| ≤ B*eps*r p*U →
      |partialU D (partialU D (fun q => Real.log (GE q)-Real.log (G q))) p| ≤
        C*eps*(theta⁻¹)^2/U^2*X^theta := by
  let K := B+3*B^3+3*B^4
  let C := 1+K
  have hKC : K ≤ C := by dsimp [C]; linarith only []
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro D Lambda O r phi OE rE phiE hs he hclosure hP hPE p hp
    U X s eps theta hU hU1 hX heps ht ht1 hr hrU hrE hl hscale
    G GE DL hDL hDGu hDG hqE hGu hG hDR hDQ
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hi : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have hi2 : theta⁻¹ ≤ (theta⁻¹)^2 := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ theta⁻¹) (sub_nonneg.mpr hi)]
  have hLJ : 1+Real.log X ≤ (theta⁻¹)^2*X^theta :=
    (one_add_log_le_rpow hX ht ht1).trans (by gcongr)
  rw [(gammaDifference_logU_higher_sources hs he hclosure hP hPE hp).2]
  have H := gammaDifference_logSecondU_algebra hB hU hU1 (Real.rpow_nonneg hX0.le s)
    hlog hLJ heps hr hrU hrE hl hscale hDL hDGu hDG hqE hGu hG hDR hDQ
  calc
    _ ≤ K*eps/U^2*((theta⁻¹)^2*X^theta) := H
    _ ≤ C*eps/U^2*((theta⁻¹)^2*X^theta) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
