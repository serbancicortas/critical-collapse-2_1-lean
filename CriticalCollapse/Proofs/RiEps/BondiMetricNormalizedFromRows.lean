module

public import CriticalCollapse.Proofs.RiEps.BondiMetricNormalized

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: assemble radial, first-incoming and higher-incoming
gamma weights with the same coefficient for the value and all jets. -/
theorem bondi_gamma_normalized_from_rows {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hg : ContDiffOn ℝ 3 g D) {p : ℝ × ℝ} (hp : p ∈ D)
    {B K R J W N U V X s : ℝ}
    (hB : 0 ≤ B) (hKB : K ≤ B) (hRB : R ≤ B) (hJB : J ≤ B)
    (hWB : W ≤ B) (hNB : N ≤ B)
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hX : 1 ≤ X)
    (hval : |g p| ≤ K*X^s)
    (hv : |partialV D g p| ≤ R*X^s/V)
    (hvv : |partialV D (partialV D g) p| ≤ R*X^s/V^2)
    (hvvv : |partialV D (partialV D (partialV D g)) p| ≤ R*X^s/V^3)
    (hu : |partialU D g p| ≤ K*X^s/U)
    (hvu : |partialV D (partialU D g) p| ≤ J*X^s/(U*V))
    (hvvu : |partialV D (partialV D (partialU D g)) p| ≤ W*X^s/(U*V^2))
    (huu : |partialU D (partialU D g) p| ≤ N*X^s/U^2*(1+Real.log X))
    (huuv : |partialU D (partialU D (partialV D g)) p| ≤ N*X^s/(U^2*V)*X)
    (huuu : |partialU D (partialU D (partialU D g)) p| ≤ N*X^s/U^3*X) :
    |g p| ≤ B*U^(-3:ℝ)*X^(s+3) ∧
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] g)) p| ≤
        B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  exact ⟨bondi_normalized_value hB hU hU1 hX (hval.trans (by gcongr)),
    bondi_gamma_normalized hD hclosure hg hp hB hU hV hX
      (hv.trans (by gcongr)) (hvv.trans (by gcongr)) (hvvv.trans (by gcongr))
      (hu.trans (by gcongr)) (hvu.trans (by gcongr)) (hvvu.trans (by gcongr))
      (huu.trans (by gcongr)) (huuv.trans (by gcongr)) (huuu.trans (by gcongr))⟩

/-- RIE-BCU: assemble the gammabar value and all its normalized
jets from the radial pullback and the higher radius rows. -/
theorem bondi_bar_normalized_from_rows {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 4 r D) {p : ℝ × ℝ} (hp : p ∈ D)
    {B R N M U V X s : ℝ}
    (hB : 0 ≤ B) (hRB : R ≤ 2*B) (hNB : N ≤ B) (hMB : M ≤ B) (hTwo : 1 ≤ B)
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hV1 : V ≤ 1)
    (hX : 1 ≤ X) (hs : 0 ≤ s)
    (hQ : |partialU D r p| ≤ 1)
    (hruu : |partialU D (partialU D r) p| ≤ N*U)
    (hruuv : |partialU D (partialU D (partialV D r)) p| ≤ M*X^s)
    (hruuvv : |partialU D (partialU D (partialV D (partialV D r))) p| ≤ N*X^s/V)
    (hruuu : |partialU D (partialU D (partialU D r)) p| ≤ N*(1+Real.log X))
    (hruuuv : |partialU D (partialU D (partialU D (partialV D r))) p| ≤
      N*X^s/U*(1+Real.log X))
    (hruuuu : |partialU D (partialU D (partialU D (partialU D r))) p| ≤
      N/U^3*X^(3/2:ℝ)) :
    let g := fun q => -2*partialU D r q
    |partialV D g p| ≤ R*X^s/V →
    |partialV D (partialV D g) p| ≤ R*X^s/V^2 →
    |partialV D (partialV D (partialV D g)) p| ≤ R*X^s/V^3 →
    |g p| ≤ (2*B)*U^(-3:ℝ)*X^(s+3) ∧
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] g)) p| ≤
        (2*B)*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  intro g hv hvv hvvv
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hval : |g p| ≤ (2*B)*X^s := by
    dsimp only [g]
    rw [abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*1 := by gcongr
      _ ≤ 2*B := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX hs)
  exact ⟨bondi_normalized_value (by positivity) hU hU1 hX hval,
    bondi_bar_normalized hD hclosure hr hp hB hU hU1 hV hV1 hX hs
      (hruu.trans (by gcongr)) (hruuv.trans (by gcongr)) (hruuvv.trans (by gcongr))
      (hruuu.trans (by gcongr)) (hruuuv.trans (by gcongr)) (hruuuu.trans (by gcongr))
      (hv.trans (by gcongr)) (hvv.trans (by gcongr)) (hvvv.trans (by gcongr))⟩

end CriticalCollapse.RiEps
