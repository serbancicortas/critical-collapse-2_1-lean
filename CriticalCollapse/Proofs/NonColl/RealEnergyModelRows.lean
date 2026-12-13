module

public import CriticalCollapse.Proofs.NonColl.RealEnergyModelBounds

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1641–1675):
the six model energy rows, at every real m ≥ 2. The constant precedes
all domains, fields and bootstrap energy exponents. Rows 3 and 9
include the low-m integrated-power transition on the actual triangle. -/
theorem l94Audit_realEnergyModelRows {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ C > 0, ∀ uIn u v δ₁ δ₂ : ℝ, (u,v) ∈ regionII c Λ uIn → |u| ≤ 1 →
      ∀ eU eV : ℝ × ℝ → ℝ,
      let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let V := l94VChart m v
      let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
      let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi V, ∫ W in lo t..V, F (t,W)
      let α := alphaC c
      ContinuousOn eU S → ContinuousOn eV S →
      B (fun p => |p.1|⁻¹ * eV p ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (lo u) V, (∫ t in u..hi W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
      B (fun p => (|p.1| ^ (1 / 2 - α) * |p.2| ^ (m - 1) + |p.1| ^ (c ^ 2)) * |eV p|) ≤
        C * |u| ^ (δ₁ / 2 + 1 + (4 * m - 1) / (8 * m ^ 2)) ∧
      B (fun p => |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (m - 1) * |eV p|) ≤
        C * |u| ^ ((δ₁ + 3 * c ^ 2 + α + 1) / 2) ∧
      B (fun p => (|p.1| ^ (-α) * |p.2| ^ (2 * m - 1) + |p.1| ^ (c ^ 2 + 2 - α)) * |eV p|) ≤
        C * |u| ^ ((δ₁ + 4 + 2 * c ^ 2 - α) / 2) ∧
      B (fun p => (|p.1| ^ (c ^ 2 + 1 / 2 - α) * |p.2| ^ (m - 1) + |p.1| ^ (2 * c ^ 2)) * |eU p|) ≤
        C * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - α) ∧
      B (fun p => |p.1| ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (m - 1) * |eU p|) ≤
        C * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) ∧
      B (fun p => (|p.1| ^ (c ^ 2 - α) * |p.2| ^ (2 * m - 1) + |p.1| ^ (2 * c ^ 2 + 2 - α)) * |eU p|) ≤
        C * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * α) / 2) := by
  intro m
  let q := c ^ 2
  let α := alphaC c
  let β := 2 - α
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hq : 3 / 4 ≤ q := hc
  have hq1 : q < 1 := hc1
  have hαeq : α = q * (q + 1) := rfl
  have hα : 0 < α := by rw [hαeq]; positivity
  have hα1 : α < 2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < q + 2 by linarith)]
  have hβ : 0 < β := by dsimp [β]; linarith
  have hm : 2 ≤ m := by dsimp [m]; rw [le_div_iff₀ (by linarith)]; linarith
  have hrel : β * (2 * m - 1) = α + q := by
    dsimp [β,α,alphaC,m,q]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  have hrel' : β * (4 * m - 1) = α + 2 * q + 2 := by nlinarith only [hrel]
  have hqm : q = 1 - 1 / (2 * m) := by
    dsimp [q,m]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  have hfa : 1 + (4 * m - 1) / (8 * m ^ 2) = (3 + q - α) / 2 := by
    rw [hαeq,hqm]
    field_simp [show m ≠ 0 by linarith]
    ring
  obtain ⟨C₃,hC₃,H₃⟩ := l94Audit_realModelPairUniform
    (A := 1) (a₁ := 1 / 2 - α) (b₁ := m - 1) (a₂ := q) (b₂ := 0)
    (d := -1) (shift := 0) (H := (3 + q - α) / 2)
    hc hc1 hΛ one_pos (by linarith) (by norm_num)
    (by change 0 < 2 * (1 / 2 - α) - (-1) + β * (2 * (m - 1) + 1) + 1; nlinarith only [hrel,hq,hα1])
    (by change 0 < 2 * q - (-1) + β * (2 * 0 + 1) + 1; nlinarith only [hq,hβ])
    (by change _ ≤ (0 + (2 * (1 / 2 - α) - (-1) + β * (2 * (m - 1) + 1) + 1)) / 2; nlinarith only [hrel])
    (by change _ ≤ (0 + (2 * q - (-1) + β * (2 * 0 + 1) + 1)) / 2; dsimp [β]; linarith only [hq])
  obtain ⟨C₅,hC₅,H₅⟩ := l94Audit_realModelUniform
    (A := 1) (a := q - 1 / 2) (b := m - 1) (d := -1) (shift := 0)
    (H := (3 * q + α + 1) / 2) hc hc1 hΛ one_pos (by linarith)
    (by change 0 < 2 * (q - 1 / 2) - (-1) + β * (2 * (m - 1) + 1) + 1; nlinarith only [hrel,hq,hα])
    (by change _ ≤ (0 + (2 * (q - 1 / 2) - (-1) + β * (2 * (m - 1) + 1) + 1)) / 2; nlinarith only [hrel])
  obtain ⟨C₇,hC₇,H₇⟩ := l94Audit_realModelPairUniform
    (A := 1) (a₁ := -α) (b₁ := 2 * m - 1) (a₂ := q + 2 - α) (b₂ := 0)
    (d := -1) (shift := 0) (H := (4 + 2 * q - α) / 2)
    hc hc1 hΛ one_pos (by linarith) (by norm_num)
    (by change 0 < 2 * (-α) - (-1) + β * (2 * (2 * m - 1) + 1) + 1; nlinarith only [hrel',hq,hα1])
    (by change 0 < 2 * (q + 2 - α) - (-1) + β * (2 * 0 + 1) + 1; nlinarith only [hq,hα1,hβ])
    (by change _ ≤ (0 + (2 * (-α) - (-1) + β * (2 * (2 * m - 1) + 1) + 1)) / 2; nlinarith only [hrel'])
    (by change _ ≤ (0 + (2 * (q + 2 - α) - (-1) + β * (2 * 0 + 1) + 1)) / 2; dsimp [β]; linarith only [hα1])
  obtain ⟨C₉,hC₉,H₉⟩ := l94Audit_realModelPairUniform
    (A := K) (a₁ := q + 1 / 2 - α) (b₁ := m - 1) (a₂ := 2 * q) (b₂ := 0)
    (d := q) (shift := β) (H := q + 2 - α)
    hc hc1 hΛ hK (by linarith) (by norm_num)
    (by change 0 < 2 * (q + 1 / 2 - α) - q + β * (2 * (m - 1) + 1) + 1; nlinarith only [hrel,hq,hα1])
    (by change 0 < 2 * (2 * q) - q + β * (2 * 0 + 1) + 1; nlinarith only [hq,hβ])
    (by change _ ≤ (β + (2 * (q + 1 / 2 - α) - q + β * (2 * (m - 1) + 1) + 1)) / 2; dsimp [β]; nlinarith only [hrel])
    (by change _ ≤ (β + (2 * (2 * q) - q + β * (2 * 0 + 1) + 1)) / 2; dsimp [β]; linarith only [hq])
  obtain ⟨C₁₀,hC₁₀,H₁₀⟩ := l94Audit_realModelUniform
    (A := K) (a := 2 * q - 1 / 2) (b := m - 1) (d := q) (shift := β)
    (H := 2 * q + 1) hc hc1 hΛ hK (by linarith)
    (by change 0 < 2 * (2 * q - 1 / 2) - q + β * (2 * (m - 1) + 1) + 1; nlinarith only [hrel,hq,hα])
    (by change _ ≤ (β + (2 * (2 * q - 1 / 2) - q + β * (2 * (m - 1) + 1) + 1)) / 2; dsimp [β]; nlinarith only [hrel])
  obtain ⟨C₁₃,hC₁₃,H₁₃⟩ := l94Audit_realModelPairUniform
    (A := K) (a₁ := q - α) (b₁ := 2 * m - 1) (a₂ := 2 * q + 2 - α) (b₂ := 0)
    (d := q) (shift := β) (H := (3 * q + 5 - 2 * α) / 2)
    hc hc1 hΛ hK (by linarith) (by norm_num)
    (by change 0 < 2 * (q - α) - q + β * (2 * (2 * m - 1) + 1) + 1; nlinarith only [hrel',hq,hα1])
    (by change 0 < 2 * (2 * q + 2 - α) - q + β * (2 * 0 + 1) + 1; nlinarith only [hq,hα1,hβ])
    (by change _ ≤ (β + (2 * (q - α) - q + β * (2 * (2 * m - 1) + 1) + 1)) / 2; dsimp [β]; nlinarith only [hrel'])
    (by change _ ≤ (β + (2 * (2 * q + 2 - α) - q + β * (2 * 0 + 1) + 1)) / 2; dsimp [β]; linarith only [hβ])
  let C := C₃ + C₅ + C₇ + C₉ + C₁₀ + C₁₃
  have Hle : C₃ ≤ C ∧ C₅ ≤ C ∧ C₇ ≤ C ∧ C₉ ≤ C ∧ C₁₀ ≤ C ∧ C₁₃ ≤ C := by
    dsimp [C]
    constructor; linarith only [hC₅,hC₇,hC₉,hC₁₀,hC₁₃]
    constructor; linarith only [hC₃,hC₇,hC₉,hC₁₀,hC₁₃]
    constructor; linarith only [hC₃,hC₅,hC₉,hC₁₀,hC₁₃]
    constructor; linarith only [hC₃,hC₅,hC₇,hC₁₀,hC₁₃]
    constructor; linarith only [hC₃,hC₅,hC₇,hC₉,hC₁₃]
    linarith only [hC₃,hC₅,hC₇,hC₉,hC₁₀]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro uIn u v δ₁ δ₂ hp hu eU eV lo V hi S B α' heU heV hA1 hA2
  have hA1' : B (fun p => |p.1| ^ (-1 : ℝ) * eV p ^ 2) ≤ 1 * |u| ^ (δ₁ + 0) := by
    simpa only [Real.rpow_neg_one,one_mul,add_zero] using hA1
  have hA2' := (l94Audit_realIncomingBulk hc hc1 hΛ hp heU hA2).1
  have J₃ := H₃ uIn u v δ₁ hp hu eV heV hA1'
  have J₅ := H₅ uIn u v δ₁ hp hu eV heV hA1'
  have J₇ := H₇ uIn u v δ₁ hp hu eV heV hA1'
  have J₉ := H₉ uIn u v δ₂ hp hu eU heU hA2'
  have J₁₀ := H₁₀ uIn u v δ₂ hp hu eU heU hA2'
  have J₁₃ := H₁₃ uIn u v δ₂ hp hu eU heU hA2'
  rw [← hfa] at J₃
  simp only [Real.rpow_zero,mul_one] at J₃ J₇ J₉ J₁₃
  have up {D X e : ℝ} (hle : D ≤ C) (h : X ≤ D * |u| ^ e) : X ≤ C * |u| ^ e :=
    h.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg u) e))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert up Hle.1 J₃ using 1 <;> (try dsimp only [q,α,α']) <;> ring
  · convert up Hle.2.1 J₅ using 1 <;> (try dsimp only [q,α,α']) <;> ring
  · convert up Hle.2.2.1 J₇ using 1 <;> (try dsimp only [q,α,α']) <;> ring
  · convert up Hle.2.2.2.1 J₉ using 1 <;> (try dsimp only [q,α,α']) <;> ring
  · convert up Hle.2.2.2.2.1 J₁₀ using 1 <;> (try dsimp only [q,α,α']) <;> ring
  · convert up Hle.2.2.2.2.2 J₁₃ using 1 <;> (try dsimp only [q,α,α']) <;> ring

end CriticalCollapse.NonColl
