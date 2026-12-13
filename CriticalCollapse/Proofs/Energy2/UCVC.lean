module

public import Mathlib

@[expose] public section

/-!
# L22-ENERGY: comparability `|u_𝒞(V)|^{2-α} ~ |V|`, `|V_𝒞(u)| ~ |u|^{2-α}`

Graph node `P:main-proposition-region-ii#uC-VC-comparability`
(`source/amendments/main-2026-12-04.tex` L.1417–1423, `equation for uC and VC`).

The Section 3/4 carriers `alphaC`, `zC`, `vCurve`, `uCurve`, `coordV` are pending
 and are not importable from the prover tree.
The statement below therefore inlines their bodies **verbatim** (character for character, as
`let`s); once those carriers land, the theorem applies to them by unfolding (the bodies are
definitionally equal):
* `α = alphaC c = c² (c² + 1)` (L.909);
* `z = zC c = -2 - 1/(2c²)` (L.909);
* `v_𝒞(u) = vCurve c Λ u = -(4^z |Λ|^{1/c²} |u|^{1 + α/c²})` (L.1301);
* `u_𝒞(v) = uCurve c Λ v = -(4^{-c² z/(c²+α)} |Λ|^{-1/(c²+α)} |v|^{c²/(c²+α)})` (L.1302–1303);
* `V(v) = coordV n v = -|v|^{1/(2n)}` (L.1242, L.1411);
* `u_𝒞(V) = u_𝒞(-|V|^{2n})` and `V_𝒞(u) = V(v_𝒞(u))` (L.1418), exactly as the `let`s `uC`, `VC`
  of the pending `regionIIEnergyEstimate` / `regionIIRect`.
-/

namespace CriticalCollapse
namespace Energy2

open Real

/-- Exponent bookkeeping: with `c² = (2n-1)/(2n)` and `α = c²(c²+1)`,
`2 - α = (6n-1)/(4n²)` (L.1420). -/
theorem two_sub_alpha_eq (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    2 - c ^ 2 * (c ^ 2 + 1) = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hcn]
  field_simp
  ring

/-- Exact form of the second comparability: `|V_𝒞(u)| = K |u|^{2-α}` for every real `u`, with
`K = (4^z |Λ|^{1/c²})^{1/(2n)} > 0`. -/
theorem abs_VC_eq (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    let α : ℝ := c ^ 2 * (c ^ 2 + 1)
    let z : ℝ := -2 - 1 / (2 * c ^ 2)
    let vC : ℝ → ℝ := fun u => -((4 : ℝ) ^ z * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + α / c ^ 2))
    let Vof : ℝ → ℝ := fun v => -|v| ^ (1 / (2 * (n : ℝ)))
    let VC : ℝ → ℝ := fun u => Vof (vC u)
    ∃ K > 0, ∀ u : ℝ, |VC u| = K * |u| ^ (2 - α) := by
  intro α z vC Vof VC
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hc2 : c ^ 2 ≠ 0 := by
    rw [hcn]; apply div_ne_zero <;> linarith
  set K0 : ℝ := (4 : ℝ) ^ z * |Λ| ^ (1 / c ^ 2) with hK0
  have hK0pos : 0 < K0 := by
    apply mul_pos (rpow_pos_of_pos (by norm_num) _)
    exact rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _
  have hexp : (1 + α / c ^ 2) * (1 / (2 * (n : ℝ))) = 2 - α := by
    have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [α]
    rw [mul_div_cancel_left₀ _ hc2, hcn]
    field_simp
    ring
  refine ⟨K0 ^ (1 / (2 * (n : ℝ))), rpow_pos_of_pos hK0pos _, fun u => ?_⟩
  have h1 : 0 ≤ |u| ^ (1 + α / c ^ 2) := rpow_nonneg (abs_nonneg u) _
  have hvC : |vC u| = K0 * |u| ^ (1 + α / c ^ 2) := by
    simp only [vC]
    rw [abs_neg]
    exact abs_of_nonneg (mul_nonneg hK0pos.le h1)
  have hpos : 0 ≤ |vC u| ^ (1 / (2 * (n : ℝ))) := rpow_nonneg (abs_nonneg _) _
  simp only [VC, Vof, abs_neg]
  rw [abs_of_nonneg hpos, hvC, mul_rpow hK0pos.le h1, ← rpow_mul (abs_nonneg u), hexp]

/-- Exact form of the first comparability: `|u_𝒞(V)|^{2-α} = K |V|` for every real `V`, with
`K = (4^{-c²z/(c²+α)} |Λ|^{-1/(c²+α)})^{2-α} > 0`. -/
theorem abs_uC_rpow_eq (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    let α : ℝ := c ^ 2 * (c ^ 2 + 1)
    let z : ℝ := -2 - 1 / (2 * c ^ 2)
    let uCv : ℝ → ℝ := fun v => -((4 : ℝ) ^ (-(c ^ 2 * z) / (c ^ 2 + α)) *
      |Λ| ^ (-1 / (c ^ 2 + α)) * |v| ^ (c ^ 2 / (c ^ 2 + α)))
    let uC : ℝ → ℝ := fun W => uCv (-|W| ^ (2 * n))
    ∃ K > 0, ∀ V : ℝ, |uC V| ^ (2 - α) = K * |V| := by
  intro α z uCv uC
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hc2pos : 0 < c ^ 2 := by
    rw [hcn]; apply div_pos <;> linarith
  set K0 : ℝ := (4 : ℝ) ^ (-(c ^ 2 * z) / (c ^ 2 + α)) * |Λ| ^ (-1 / (c ^ 2 + α)) with hK0
  have hK0pos : 0 < K0 := by
    apply mul_pos (rpow_pos_of_pos (by norm_num) _)
    exact rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _
  have hexp : ((2 * n : ℕ) : ℝ) * (c ^ 2 / (c ^ 2 + α)) * (2 - α) = 1 := by
    have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
    have h6 : 6 * (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [α]
    push_cast
    rw [hcn]
    field_simp
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  refine ⟨K0 ^ (2 - α), rpow_pos_of_pos hK0pos _, fun V => ?_⟩
  have hW : |-|V| ^ (2 * n)| = |V| ^ (2 * n) := by
    rw [abs_neg, abs_of_nonneg (pow_nonneg (abs_nonneg V) _)]
  have h1 : 0 ≤ |-|V| ^ (2 * n)| ^ (c ^ 2 / (c ^ 2 + α)) := rpow_nonneg (abs_nonneg _) _
  have huC : |uC V| = K0 * |-|V| ^ (2 * n)| ^ (c ^ 2 / (c ^ 2 + α)) := by
    simp only [uC, uCv]
    rw [abs_neg]
    exact abs_of_nonneg (mul_nonneg hK0pos.le h1)
  rw [huC, mul_rpow hK0pos.le h1, hW, ← rpow_natCast, ← rpow_mul (abs_nonneg V),
    ← rpow_mul (abs_nonneg V), hexp, rpow_one]

/-- Graph node `P:main-proposition-region-ii#uC-VC-comparability`
(`source/amendments/main-2026-12-04.tex` L.1417–1423): for `n ≥ 4`, `c² = (2n-1)/(2n)`,
`α = c²(c²+1)` and `Λ < 0`, one has `2 - α = (6n-1)/(4n²)`, and there is a constant
`C = C(n, |Λ|) > 0` such that for all `V` and `u`,
`C⁻¹ |V| ≤ |u_𝒞(V)|^{2-α} ≤ C |V|` and `C⁻¹ |u|^{2-α} ≤ |V_𝒞(u)| ≤ C |u|^{2-α}`, where
`u_𝒞(V) = u_𝒞(v(V))`, `v(V) = -|V|^{2n}`, and `V_𝒞(u) = V(v_𝒞(u))` (`equation for uC and VC`).
The carriers `alphaC`, `zC`, `vCurve`, `uCurve`, `coordV` are inlined verbatim (module doc). -/
theorem uCVC_comparability (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    let α : ℝ := c ^ 2 * (c ^ 2 + 1)
    let z : ℝ := -2 - 1 / (2 * c ^ 2)
    let vC : ℝ → ℝ := fun u => -((4 : ℝ) ^ z * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + α / c ^ 2))
    let uCv : ℝ → ℝ := fun v => -((4 : ℝ) ^ (-(c ^ 2 * z) / (c ^ 2 + α)) *
      |Λ| ^ (-1 / (c ^ 2 + α)) * |v| ^ (c ^ 2 / (c ^ 2 + α)))
    let Vof : ℝ → ℝ := fun v => -|v| ^ (1 / (2 * (n : ℝ)))
    let uC : ℝ → ℝ := fun W => uCv (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun u => Vof (vC u)
    2 - α = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
      ∃ C > 0, ∀ V u : ℝ,
        (C⁻¹ * |V| ≤ |uC V| ^ (2 - α) ∧ |uC V| ^ (2 - α) ≤ C * |V|) ∧
        (C⁻¹ * |u| ^ (2 - α) ≤ |VC u| ∧ |VC u| ≤ C * |u| ^ (2 - α)) := by
  intro α z vC uCv Vof uC VC
  have hn1 : 1 ≤ n := by omega
  refine ⟨two_sub_alpha_eq n hn1 c hcn, ?_⟩
  obtain ⟨K1, hK1, h1⟩ := abs_uC_rpow_eq n hn1 c hcn Λ hΛ
  obtain ⟨K2, hK2, h2⟩ := abs_VC_eq n hn1 c hcn Λ hΛ
  have hK1i : 0 < K1⁻¹ := inv_pos.mpr hK1
  have hK2i : 0 < K2⁻¹ := inv_pos.mpr hK2
  set C : ℝ := K1 + K1⁻¹ + K2 + K2⁻¹ with hC
  have hCpos : 0 < C := by positivity
  have hle : ∀ K : ℝ, 0 < K → K ≤ C → K⁻¹ ≤ C → C⁻¹ ≤ K ∧ K ≤ C := by
    intro K hK hKC hKiC
    refine ⟨?_, hKC⟩
    have := inv_anti₀ (inv_pos.mpr hK) hKiC
    simpa using this
  obtain ⟨a1, b1⟩ := hle K1 hK1 (by linarith) (by linarith)
  obtain ⟨a2, b2⟩ := hle K2 hK2 (by linarith) (by linarith)
  refine ⟨C, hCpos, fun V u => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rw [h1 V]; exact mul_le_mul_of_nonneg_right a1 (abs_nonneg V)
  · rw [h1 V]; exact mul_le_mul_of_nonneg_right b1 (abs_nonneg V)
  · rw [h2 u]; exact mul_le_mul_of_nonneg_right a2 (rpow_nonneg (abs_nonneg u) _)
  · rw [h2 u]; exact mul_le_mul_of_nonneg_right b2 (rpow_nonneg (abs_nonneg u) _)

end Energy2
end CriticalCollapse
