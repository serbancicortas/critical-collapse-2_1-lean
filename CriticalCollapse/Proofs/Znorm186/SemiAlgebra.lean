module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179

/-- Graph node C3X-Z2 (136–138): the Z seminorm ignores a minus sign. -/
theorem zSemi_neg (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    zSemi α Ω (fun p => -f p) = zSemi α Ω f := by
  unfold zSemi holderSemi weightedSemi
  simp only [neg_sub_neg, abs_sub_comm]

/-- Graph node C3X-Z2 (136–138): the Z seminorm is subadditive on differences. -/
theorem zSemi_sub (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    zSemi α Ω (fun p => f p - g p) ≤ zSemi α Ω f + zSemi α Ω g := by
  simpa only [sub_eq_add_neg, zSemi_neg] using zSemi_add_le α Ω f (fun p => -g p)

/-- Graph node C3X-Z2: the product seminorm estimate
with separate real value and seminorm bounds, preserving linear dependence. -/
theorem zSemi_mul_bound {α : ℝ} {Ω : Set (ℝ × ℝ)} {a b u v : ℝ}
    {f g : ℝ × ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : supNorm Ω f ≤ ENNReal.ofReal a) (hg : supNorm Ω g ≤ ENNReal.ofReal b)
    (hfu : zSemi α Ω f ≤ ENNReal.ofReal u) (hgv : zSemi α Ω g ≤ ENNReal.ofReal v) :
    zSemi α Ω (fun p => f p*g p) ≤ ENNReal.ofReal (a*v+u*b) := by
  have hfn : zNorm α Ω f < ⊤ :=
    lt_of_le_of_lt (add_le_add hf hfu) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hgn : zNorm α Ω g < ⊤ :=
    lt_of_le_of_lt (add_le_add hg hgv) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  refine (zSemi_mul_le α Ω f g hfn hgn).1.trans ?_
  calc _ ≤ ENNReal.ofReal a * ENNReal.ofReal v + ENNReal.ofReal u * ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (a*v+u*b) := by
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hu,
        ← ENNReal.ofReal_add (mul_nonneg ha hv) (mul_nonneg hu hb)]

/-- Graph node C3X-Z2: multiplying by a real constant
scales a finite seminorm bound without adding a value contribution. -/
theorem zSemi_const_mul_bound {α : ℝ} {Ω : Set (ℝ × ℝ)} {a u : ℝ}
    (c : ℝ) {f : ℝ × ℝ → ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hf : supNorm Ω f ≤ ENNReal.ofReal a)
    (hfu : zSemi α Ω f ≤ ENNReal.ofReal u) :
    zSemi α Ω (fun p => c*f p) ≤ ENNReal.ofReal (|c| * u) := by
  have hcz : zSemi α Ω (fun _ : ℝ × ℝ => c) ≤ ENNReal.ofReal 0 := by
    unfold zSemi holderSemi weightedSemi
    simp
  simpa using zSemi_mul_bound (abs_nonneg c) ha (le_refl 0) hu
    (supNorm_le_ofReal (fun _ _ => le_rfl)) hf hcz hfu

end CriticalCollapse.Znorm186
