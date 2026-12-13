module

public import CriticalCollapse.Proofs.NonColl.RealMonomialEnergy

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1641–1675):
a real model monomial has a positive coefficient chosen before the domain,
energy exponent and scalar field, including the low-m integrated powers. -/
theorem l94Audit_realModelUniform {c Λ A a b d shift H : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 < A)
    (hb : -1 < 2 * b)
    (hE : 0 < 2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1)
    (hH : H ≤ (shift + (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1)) / 2) :
    ∃ C > 0, ∀ uIn u v δ : ℝ, (u,v) ∈ regionII c Λ uIn → |u| ≤ 1 →
      ∀ f : ℝ × ℝ → ℝ,
      let m := 1 / (2 * (1 - c ^ 2))
      let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let V := l94VChart m v
      let hi := uCurve c Λ (inverseVChart m V)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
      let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi, ∫ W in lo t..V, F (t,W)
      ContinuousOn f S → B (fun p => |p.1| ^ d * f p ^ 2) ≤ A * |u| ^ (δ + shift) →
      B (fun p => |p.1| ^ a * |p.2| ^ b * |f p|) ≤ C * |u| ^ (δ / 2 + H) := by
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  let E := 2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1
  let C := (A + K ^ (2 * b + 1) / ((2 * b + 1) * E)) / 2
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hEp : 0 < E := hE
  have hbp : 0 < 2 * b + 1 := by linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro uIn u v δ hp hu f m lo V hi S B hf hF
  have H' := l94Audit_realModelProduct hc hc1 hΛ hp hf hF hb hE
  refine H'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hp.2.1.ne) hu ?_) hC.le)
  linarith only [hH]

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1641–1675):
two real model monomials with the same source target share one coefficient,
fixed before the bootstrap domains, exponents and fields. -/
theorem l94Audit_realModelPairUniform {c Λ A a₁ b₁ a₂ b₂ d shift H : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 < A)
    (hb₁ : -1 < 2 * b₁) (hb₂ : -1 < 2 * b₂)
    (hE₁ : 0 < 2 * a₁ - d + (2 - alphaC c) * (2 * b₁ + 1) + 1)
    (hE₂ : 0 < 2 * a₂ - d + (2 - alphaC c) * (2 * b₂ + 1) + 1)
    (hH₁ : H ≤ (shift + (2 * a₁ - d + (2 - alphaC c) * (2 * b₁ + 1) + 1)) / 2)
    (hH₂ : H ≤ (shift + (2 * a₂ - d + (2 - alphaC c) * (2 * b₂ + 1) + 1)) / 2) :
    ∃ C > 0, ∀ uIn u v δ : ℝ, (u,v) ∈ regionII c Λ uIn → |u| ≤ 1 →
      ∀ f : ℝ × ℝ → ℝ,
      let m := 1 / (2 * (1 - c ^ 2))
      let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let V := l94VChart m v
      let hi := uCurve c Λ (inverseVChart m V)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
      let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi, ∫ W in lo t..V, F (t,W)
      ContinuousOn f S → B (fun p => |p.1| ^ d * f p ^ 2) ≤ A * |u| ^ (δ + shift) →
      B (fun p => (|p.1| ^ a₁ * |p.2| ^ b₁ + |p.1| ^ a₂ * |p.2| ^ b₂) * |f p|) ≤
        C * |u| ^ (δ / 2 + H) := by
  obtain ⟨C₁,hC₁,H₁⟩ := l94Audit_realModelUniform hc hc1 hΛ hA hb₁ hE₁ hH₁
  obtain ⟨C₂,hC₂,H₂⟩ := l94Audit_realModelUniform hc hc1 hΛ hA hb₂ hE₂ hH₂
  refine ⟨C₁+C₂,add_pos hC₁ hC₂,?_⟩
  intro uIn u v δ hp hu f m lo V hi S B hf hF
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  have hcont (a b : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a * |p.2| ^ b * |f p|) S :=
    ((Bulk.power_fst_continuous (fun p h => (hneg p h).1) _).mul
      (Bulk.power_snd_continuous (fun p h => (hneg p h).2) _)).mul hf.abs
  have heq := l94Audit_realBulkCongr hc hc1 hΛ hp
    (f := fun p => (|p.1| ^ a₁ * |p.2| ^ b₁ + |p.1| ^ a₂ * |p.2| ^ b₂) * |f p|)
    (g := fun p => |p.1| ^ a₁ * |p.2| ^ b₁ * |f p| + |p.1| ^ a₂ * |p.2| ^ b₂ * |f p|)
    (fun p hp => add_mul _ _ _)
  change B (fun p => (|p.1| ^ a₁ * |p.2| ^ b₁ + |p.1| ^ a₂ * |p.2| ^ b₂) * |f p|) =
    B (fun p => |p.1| ^ a₁ * |p.2| ^ b₁ * |f p| + |p.1| ^ a₂ * |p.2| ^ b₂ * |f p|) at heq
  have hadd := l94Audit_realBulkAdd hc hc1 hΛ hp (hcont a₁ b₁) (hcont a₂ b₂)
  change B (fun p => |p.1| ^ a₁ * |p.2| ^ b₁ * |f p| + |p.1| ^ a₂ * |p.2| ^ b₂ * |f p|) =
    B (fun p => |p.1| ^ a₁ * |p.2| ^ b₁ * |f p|) +
    B (fun p => |p.1| ^ a₂ * |p.2| ^ b₂ * |f p|) at hadd
  rw [heq,hadd]
  exact (add_le_add (H₁ uIn u v δ hp hu f hf hF) (H₂ uIn u v δ hp hu f hf hF)).trans_eq
    (by ring)

end CriticalCollapse.NonColl
