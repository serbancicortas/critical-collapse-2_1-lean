module

public import CriticalCollapse.Proofs.ReadyD179.Lapse3
public import CriticalCollapse.Proofs.CtxSmall3.L1SourceFirst

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179

/-- Graph node C3X-Z2 (136–138): sums obey the Z triangle inequality. -/
theorem zNorm_add (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    zNorm α Ω (fun p => f p + g p) ≤ zNorm α Ω f + zNorm α Ω g :=
  zNorm_add_le α Ω f g

/-- Graph node C3X-Z2 (136–138): constants have Z norm at most their absolute value. -/
theorem zNorm_const (α : ℝ) (Ω : Set (ℝ × ℝ)) (c : ℝ) :
    zNorm α Ω (fun _ => c) ≤ ENNReal.ofReal |c| :=
  zNorm_const_le α Ω c

/-- Graph node C3X-Z2: real upper bounds multiply in the Z algebra. -/
theorem zNorm_mul_bound {α : ℝ} {Ω : Set (ℝ × ℝ)} {a b : ℝ}
    {f g : ℝ × ℝ → ℝ} (ha : 0 ≤ a)
    (hf : zNorm α Ω f ≤ ENNReal.ofReal a)
    (hg : zNorm α Ω g ≤ ENNReal.ofReal b) :
    zNorm α Ω (fun p => f p * g p) ≤ ENNReal.ofReal (a*b) := by
  simpa using zNorm_mul3_le_real (α := α) (Ω := Ω) 1 a b f g ha hf hg

/-- Graph node C3X-Z2 (136–138): the Z norm is unchanged by negation. -/
theorem zNorm_neg (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    zNorm α Ω (fun p => -f p) = zNorm α Ω f := by
  unfold zNorm supNorm zSemi holderSemi weightedSemi
  simp only [abs_neg, neg_sub_neg, abs_sub_comm]

/-- Graph node C3X-Z2 (136–138): differences obey the Z triangle inequality. -/
theorem zNorm_sub (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    zNorm α Ω (fun p => f p - g p) ≤ zNorm α Ω f + zNorm α Ω g := by
  simpa only [sub_eq_add_neg, zNorm_neg] using zNorm_add α Ω f (fun p => -g p)

/-- Graph node C3X-Z2 (136–138): scalar multiplication preserves a real bound. -/
theorem zNorm_const_mul_bound {α : ℝ} {Ω : Set (ℝ × ℝ)} {a : ℝ}
    (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : zNorm α Ω f ≤ ENNReal.ofReal a) :
    zNorm α Ω (fun p => c*f p) ≤ ENNReal.ofReal (|c| * a) :=
  zNorm_mul_bound (abs_nonneg c) (zNorm_const α Ω c) hf

end CriticalCollapse.Znorm186
