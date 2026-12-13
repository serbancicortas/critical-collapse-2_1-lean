module

public import CriticalCollapse.Proofs.Ria279.ClippedEpsDomainSeven
public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull NCData Ri211 Riabc272

/-- Graph node R63B-3-SRC-CLIPPED (RR-63A-CLOSE §3–4):
for `4 ≤ n`, `Λ < 0`, `c^2 = (2n-1)/(2n)`, and `eps ∈ [0, 1/16]`, the `c_eps` parameter pair
`((cEps c eps)^2, curveCoeffEps c Λ eps)` belongs to the compact parameter box `campaignParameters n Λ`. -/
theorem r63b3srcClipped_epsParameters8 {n : ℕ} {Λ c eps : ℝ} (hn : 4 ≤ n) (_hΛ : Λ < 0)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 16) :
    ((cEps c eps) ^ 2, curveCoeffEps c Λ eps) ∈ campaignParameters n Λ := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hcEq : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
    rw [hc]
    have : (0 : ℝ) < n := by positivity
    field_simp
  have hc78 : (7 / 8 : ℝ) ≤ c ^ 2 := by
    rw [hcEq]
    have hden : 1 / (2 * (n : ℝ)) ≤ 1 / 8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have h1eps0 : (15 / 16 : ℝ) ≤ 1 - eps := by linarith
  have h1eps1 : 1 - eps ≤ 1 := by linarith
  have hsq_low : (3 / 4 : ℝ) ≤ (cEps c eps) ^ 2 := by
    unfold cEps
    rw [mul_pow]
    have h225 : (225 / 256 : ℝ) ≤ (1 - eps) ^ 2 := by nlinarith only [h1eps0]
    nlinarith only [h225, hc78]
  have hsq_hi : (cEps c eps) ^ 2 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    unfold cEps
    rw [mul_pow, ← hcEq]
    have h1sq : (1 - eps) ^ 2 ≤ 1 := by nlinarith only [h1eps0, h1eps1]
    nlinarith only [h1sq, hc78]
  have hz_low : -4 ≤ zEps c eps := by
    unfold zEps
    have hden : (3 / 2 : ℝ) ≤ 2 * (cEps c eps) ^ 2 := by linarith only [hsq_low]
    have hinv : 1 / (2 * (cEps c eps) ^ 2) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hden]
    linarith only [hinv]
  have hz_hi : zEps c eps ≤ -2 := by
    unfold zEps
    have hpos : 0 ≤ 1 / (2 * (cEps c eps) ^ 2) := by positivity
    linarith only [hpos]
  refine ⟨((cEps c eps) ^ 2, zEps c eps), ⟨⟨hsq_low, hsq_hi⟩, ⟨hz_low, hz_hi⟩⟩, ?_⟩
  rfl

/-- Graph node R63B-3-SRC-CLIPPED:
the `ε`-region `regionIEps` is contained in `regionK ((cEps c eps)^2) (curveCoeffEps c Λ eps) uIn`. -/
theorem r63b3srcClipped_epsRegion8 {uIn uEps c Λ eps : ℝ} (hc : cEps c eps ≠ 0) (huEps : uEps < 0) :
    regionIEps uIn uEps c Λ eps ⊆ regionK ((cEps c eps) ^ 2) (curveCoeffEps c Λ eps) uIn := by
  intro p hp
  have hratio : alphaEps c eps / (cEps c eps) ^ 2 = (cEps c eps) ^ 2 + 1 := by
    unfold alphaEps
    field_simp [hc]
  have hv : p.2 ≤ -(curveCoeffEps c Λ eps * |p.1| ^ ((cEps c eps) ^ 2 + 2)) := by
    have hpv := hp.2.2.2
    unfold vCurveEps at hpv
    unfold curveCoeffEps
    rw [hratio] at hpv
    have hex : 1 + ((cEps c eps) ^ 2 + 1) = (cEps c eps) ^ 2 + 2 := by ring
    rw [hex] at hpv
    linarith only [hpv]
  exact ⟨hp.1, lt_of_le_of_lt hp.2.1 huEps, hp.2.2.1, hv⟩


end CriticalCollapse.Ria279
