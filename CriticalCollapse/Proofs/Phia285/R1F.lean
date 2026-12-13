module

public import CriticalCollapse.Proofs.Phia285.R1FScalar
public import CriticalCollapse.Proofs.Phia285.R1FRootBounds

@[expose] public section
namespace CriticalCollapse.Phia285

open Set

/-- Graph node `R1F-T` ( L.252–261):
all crude transport-region bounds, in source order (a) radius comparison,
(b) radius derivatives 1–4, (c) incoming scalar derivatives with b=0,1,2,
(d) inverse-square-root derivatives 0–3, (e) square-root derivatives 1–3.
One constant depends only on c, |Λ| and δ, before the initial time and fields.
The threshold is the literal `R1F-U` threshold; the fourth radius input is crude. -/
theorem r1fT (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ → HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, p.2 / p.1 ≤ 1 - δ →
          (δ * |p.1| / C ≤ r p ∧ r p ≤ |p.1|) ∧
          (|partialV R r p| ≤ C ∧
           |partialV R (partialV R r) p| ≤ C * |p.2| ^ (-1 : ℝ) ∧
           |partialV R (partialV R (partialV R r)) p| ≤ C * |p.2| ^ (-2 : ℝ) ∧
           |partialV R (partialV R (partialV R (partialV R r))) p| ≤ C * |p.2| ^ (-3 : ℝ)) ∧
          (|partialU R φ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
           |partialV R (partialU R φ) p| ≤ C * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ)) ∧
           |partialV R (partialV R (partialU R φ)) p| ≤ C * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ))) ∧
          (|(Real.sqrt (r p))⁻¹| ≤ C * |p.1| ^ (-(1 / 2 : ℝ)) ∧
           |partialV R (fun q => (Real.sqrt (r q))⁻¹) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-1 : ℝ)) ∧
           |partialV R (partialV R (fun q => (Real.sqrt (r q))⁻¹)) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-2 : ℝ)) ∧
           |partialV R (partialV R (partialV R (fun q => (Real.sqrt (r q))⁻¹))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-3 : ℝ))) ∧
          (|partialV R (fun q => Real.sqrt (r q)) p| ≤ C * |p.1| ^ (-(1 / 2 : ℝ)) ∧
           |partialV R (partialV R (fun q => Real.sqrt (r q))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-1 : ℝ)) ∧
           |partialV R (partialV R (partialV R (fun q => Real.sqrt (r q)))) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-2 : ℝ))) := by
  intro U_F
  obtain ⟨Cr, hCr, HR⟩ := r1fT_radiusBounds Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cf, hCf, HF⟩ := r1fT_scalarBounds Λ hΛ c hc₁ hc₂ δ hδ hδ1
  obtain ⟨Cz, hCz, HZ⟩ := r1fT_rootBounds Λ hΛ c hc₁ hc₂ δ hδ hδ1
  let C := max Cr (max Cf Cz)
  have hrC : Cr ≤ C := le_max_left _ _
  have hfC : Cf ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hzC : Cz ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCr.trans_le hrC, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp hx
  obtain ⟨hrlo, hrhi, hr₁, hr₂, hr₃, hr₄⟩ := HR uIn huIn Ω2 r φ hs hdata p hp hx
  obtain ⟨hφ₀, hφ₁, hφ₂⟩ := HF uIn huIn Ω2 r φ hs hdata p hp hx
  obtain ⟨hz₀, hz₁, hz₂, hz₃, hs₁, hs₂, hs₃⟩ := HZ uIn huIn Ω2 r φ hs hdata p hp hx
  refine ⟨⟨(div_le_div_of_nonneg_left (by positivity) hCr hrC).trans hrlo, hrhi⟩,
    ⟨hr₁.trans hrC, hr₂.trans (mul_le_mul_of_nonneg_right hrC (by positivity)),
      hr₃.trans (mul_le_mul_of_nonneg_right hrC (by positivity)),
      hr₄.trans (mul_le_mul_of_nonneg_right hrC (by positivity))⟩,
    ⟨hφ₀.trans (mul_le_mul_of_nonneg_right hfC (by positivity)),
      hφ₁.trans (mul_le_mul_of_nonneg_right hfC (by positivity)),
      hφ₂.trans (mul_le_mul_of_nonneg_right hfC (by positivity))⟩,
    ⟨hz₀.trans (mul_le_mul_of_nonneg_right hzC (by positivity)),
      hz₁.trans (mul_le_mul_of_nonneg_right hzC (by positivity)),
      hz₂.trans (mul_le_mul_of_nonneg_right hzC (by positivity)),
      hz₃.trans (mul_le_mul_of_nonneg_right hzC (by positivity))⟩,
    ⟨hs₁.trans (mul_le_mul_of_nonneg_right hzC (by positivity)),
      hs₂.trans (mul_le_mul_of_nonneg_right hzC (by positivity)),
      hs₃.trans (mul_le_mul_of_nonneg_right hzC (by positivity))⟩⟩

end CriticalCollapse.Phia285
