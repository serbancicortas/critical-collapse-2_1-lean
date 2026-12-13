module

public import CriticalCollapse.Proofs.NonColl.RealEnergyCalculus
public import CriticalCollapse.Proofs.Riia291.EnergyLinearity

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Rii283 Rii283.Bulk RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1638–1675):
the five algebraic pieces of the weighted physical error for real m ≥ 2.
This component uses the explicit source coefficient and scalar majorants. -/
theorem l94Audit_realChartErrorPointwise {m : ℝ} (hm : 2 ≤ m) {x y c L F a b theta eta eU eV : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L)
    (hF : |F| ≤ L * (x ^ (1 / 2 - alphaC c) * y ^ (m - 1) + x ^ (c ^ 2)))
    (ha : |a| ≤ L * x ^ (c ^ 2))
    (hb : |b| ≤ L * x ^ (1 - alphaC c) * (y ^ (2 * m - 1) + x ^ (c ^ 2 + 2)))
    (htheta : |theta| ≤ L * x ^ (-(1 / 2) : ℝ) * y ^ (m - 1))
    (heta : |eta| ≤ L * x ^ (-1 : ℝ)) :
    |-F - (2 * m)⁻¹ * a * (eV + theta) - b * (eU + eta)| ≤
      L * (x ^ (1 / 2 - alphaC c) * y ^ (m - 1) + x ^ (c ^ 2)) +
      L * x ^ (c ^ 2) * |eV| +
      L ^ 2 * x ^ (c ^ 2 - 1 / 2) * y ^ (m - 1) +
      L * (x ^ (1 - alphaC c) * (y ^ (2 * m - 1) + x ^ (c ^ 2 + 2))) * |eU| +
      L ^ 2 * (x ^ (-alphaC c) * y ^ (2 * m - 1) + x ^ (c ^ 2 + 2 - alphaC c)) := by
  have hk0 : 0 ≤ (2 * m)⁻¹ := by positivity
  have hk1 : (2 * m)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
  have hA : |(2 * m)⁻¹ * a * (eV + theta)| ≤ |a| * (|eV| + |theta|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hk0]
    calc
      _ ≤ ((2 * m)⁻¹ * |a|) * (|eV| + |theta|) :=
        mul_le_mul_of_nonneg_left (abs_add_le eV theta) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hk1 (abs_nonneg a)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |eV| + |theta|)
  have hB : |b * (eU + eta)| ≤ |b| * (|eU| + |eta|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le eU eta) (abs_nonneg b)
  have hbase : |-F - (2 * m)⁻¹ * a * (eV + theta) - b * (eU + eta)| ≤
      |F| + |a| * (|eV| + |theta|) + |b| * (|eU| + |eta|) := by
    have hsub (s t : ℝ) : |s - t| ≤ |s| + |t| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le s 0 t
    have htri := (hsub (-F - (2 * m)⁻¹ * a * (eV + theta)) (b * (eU + eta))).trans
      (add_le_add (hsub (-F) ((2 * m)⁻¹ * a * (eV + theta))) le_rfl)
    rw [abs_neg] at htri
    exact htri.trans (add_le_add (add_le_add le_rfl hA) hB)
  have hAp := mul_le_mul ha (add_le_add le_rfl htheta)
    (by positivity : 0 ≤ |eV| + |theta|) (by positivity : 0 ≤ L * x ^ (c ^ 2))
  have hBp := mul_le_mul hb (add_le_add le_rfl heta)
    (by positivity : 0 ≤ |eU| + |eta|)
    (by positivity : 0 ≤ L * x ^ (1 - alphaC c) * (y ^ (2 * m - 1) + x ^ (c ^ 2 + 2)))
  have hθ : x ^ (c ^ 2) * x ^ (-(1 / 2) : ℝ) = x ^ (c ^ 2 - 1 / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
  have hη₁ : x ^ (1 - alphaC c) * x ^ (-1 : ℝ) = x ^ (-alphaC c) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hη₂ : x ^ (1 - alphaC c) * x ^ (c ^ 2 + 2) * x ^ (-1 : ℝ) =
      x ^ (c ^ 2 + 2 - alphaC c) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ L * (x ^ (1 / 2 - alphaC c) * y ^ (m - 1) + x ^ (c ^ 2)) +
        (L * x ^ (c ^ 2)) * (|eV| + L * x ^ (-(1 / 2) : ℝ) * y ^ (m - 1)) +
        (L * x ^ (1 - alphaC c) * (y ^ (2 * m - 1) + x ^ (c ^ 2 + 2))) *
          (|eU| + L * x ^ (-1 : ℝ)) := hbase.trans (add_le_add (add_le_add hF hAp) hBp)
    _ = L * (x ^ (1 / 2 - alphaC c) * y ^ (m - 1) + x ^ (c ^ 2)) +
        L * x ^ (c ^ 2) * |eV| + L ^ 2 * (x ^ (c ^ 2) * x ^ (-(1 / 2) : ℝ)) * y ^ (m - 1) +
        L * (x ^ (1 - alphaC c) * (y ^ (2 * m - 1) + x ^ (c ^ 2 + 2))) * |eU| +
        L ^ 2 * ((x ^ (1 - alphaC c) * x ^ (-1 : ℝ)) * y ^ (2 * m - 1) +
          (x ^ (1 - alphaC c) * x ^ (c ^ 2 + 2) * x ^ (-1 : ℝ))) := by ring
    _ = _ := by rw [hθ, hη₁, hη₂]


/-- Graph node L94-AUDIT (L1294-CLOSE §3.4): finite linearity of the actual error decomposition. -/
theorem l94Audit_realBulkListSum {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (fs : List (ℝ × ℝ → ℝ)) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    (∀ f ∈ fs, ContinuousOn f S) →
    B (fun q => (fs.map (fun f => f q)).sum) = (fs.map B).sum := by
  intro m a V b S B hfs
  induction fs with
  | nil => simp [B]
  | cons f fs ih =>
    have hf := hfs f (by simp)
    have htail : ∀ g ∈ fs, ContinuousOn g S := fun g hg => hfs g (by simp [hg])
    have hcont := continuousOn_list_sum fs htail
    simp only [List.map_cons,List.sum_cons]
    have hAdd : B (fun q => f q + (fs.map (fun g => g q)).sum) =
        B f + B (fun q => (fs.map (fun g => g q)).sum) := l94Audit_realBulkAdd hc hc1 hΛ hp hf hcont
    rw [hAdd,ih htail]

end CriticalCollapse.NonColl
