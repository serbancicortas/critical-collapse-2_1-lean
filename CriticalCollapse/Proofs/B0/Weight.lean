module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

/-!
# B0-WEIGHT: weight bookkeeping on `C₀⁻`

Graph node B0-WEIGHT. All quantities
are functions of `u` on `C₀⁻ = {(u,0) : u_in ≤ u < 0}` (one-sided limits from `ℛ^II`). A quantity
`Q` has weight `≥ s` if `|Q(u,0)| ≲ |u|^s`. The base bounds are the weights of the table
(L.256–L.262), the lower bound `r(u,0) ≥ |u|/2` gives `1/r` weight `-1`, and the formulas
(F1)–(F5) express the order-4/5 mixed derivatives in terms of the
base quantities. The conclusion (L.274–L.277) is the weighted bound for each left-hand side, with
a constant depending only on the base constant and `Λ`.
-/

namespace CriticalCollapse
namespace B0

open Set

/-! ### The weight calculus (pointwise) -/

/--: the pointwise weighted bound `|x| ≤ C |u|^s` ("`x` has weight `s` at
`u` with constant `C`"). -/
def WB (C s u x : ℝ) : Prop := |x| ≤ C * |u| ^ s

namespace WB

variable {A B C s t m u x y : ℝ}

lemma of_le (h : |x| ≤ C * |u| ^ s) : WB C s u x := h

lemma nonneg_const (hu : u ≠ 0) (h : WB A s u x) : 0 ≤ A := by
  have hp : 0 < |u| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hu) s
  have h0 : 0 ≤ A * |u| ^ s := le_trans (abs_nonneg x) h
  by_contra hA
  have hA' : A < 0 := lt_of_not_ge hA
  nlinarith

/-- Weights add under products. -/
lemma mul (hu : u ≠ 0) (hx : WB A s u x) (hy : WB B t u y) (hm : s + t = m) :
    WB (A * B) m u (x * y) := by
  unfold WB at *
  rw [← hm, abs_mul, Real.rpow_add (abs_pos.mpr hu)]
  calc |x| * |y| ≤ (A * |u| ^ s) * (B * |u| ^ t) :=
        mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
    _ = A * B * (|u| ^ s * |u| ^ t) := by ring

/-- A sum of terms of the same weight has that weight. -/
lemma add (hx : WB A s u x) (hy : WB B s u y) : WB (A + B) s u (x + y) := by
  unfold WB at *
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ A * |u| ^ s + B * |u| ^ s := add_le_add hx hy
    _ = (A + B) * |u| ^ s := by ring

lemma sub (hx : WB A s u x) (hy : WB B s u y) : WB (A + B) s u (x - y) := by
  unfold WB at *
  calc |x - y| ≤ |x| + |y| := abs_sub x y
    _ ≤ A * |u| ^ s + B * |u| ^ s := add_le_add hx hy
    _ = (A + B) * |u| ^ s := by ring

/-- Since `|u| ≤ 1`, a sum has the minimum weight of its terms. -/
lemma add_min (hu : u ≠ 0) (hu1 : |u| ≤ 1) (hx : WB A s u x) (hy : WB B t u y) :
    WB (A + B) (min s t) u (x + y) := by
  have hA := nonneg_const hu hx
  have hB := nonneg_const hu hy
  have hpos : 0 < |u| := abs_pos.mpr hu
  have e1 : |u| ^ s ≤ |u| ^ min s t :=
    Real.rpow_le_rpow_of_exponent_ge hpos hu1 (min_le_left s t)
  have e2 : |u| ^ t ≤ |u| ^ min s t :=
    Real.rpow_le_rpow_of_exponent_ge hpos hu1 (min_le_right s t)
  unfold WB at *
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ A * |u| ^ s + B * |u| ^ t := add_le_add hx hy
    _ ≤ A * |u| ^ min s t + B * |u| ^ min s t :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hA) (mul_le_mul_of_nonneg_left e2 hB)
    _ = (A + B) * |u| ^ min s t := by ring

lemma neg (hx : WB A s u x) : WB A s u (-x) := by
  unfold WB at *; rwa [abs_neg]

/-- Constants have weight `0`: multiplying by a constant keeps the weight. -/
lemma smul (c : ℝ) (hx : WB A s u x) : WB (|c| * A) s u (c * x) := by
  unfold WB at *
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)

lemma of_eq (h : x = y) (hy : WB A s u y) : WB A s u x := h ▸ hy

lemma exp_eq (h : s = t) (hx : WB A s u x) : WB A t u x := h ▸ hx

lemma const_le (hAB : A ≤ B) (hx : WB A s u x) : WB B s u x := by
  unfold WB at *
  exact le_trans hx (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (abs_nonneg u) s))

/-- `r ≥ |u|/2` gives `1/r` weight `-1`. -/
lemma inv_of_lower (hu : u ≠ 0) {r : ℝ} (hr : |u| / 2 ≤ r) : WB 2 (-1) u r⁻¹ := by
  have hpos : 0 < |u| := abs_pos.mpr hu
  have hr0 : 0 < r := by linarith
  unfold WB
  rw [abs_of_pos (inv_pos.mpr hr0), Real.rpow_neg_one]
  rw [inv_le_comm₀ hr0 (by positivity)]
  rw [mul_inv, inv_inv]
  linarith

end WB

/-! ### Function-level weights: products add, sums take the minimum -/

/--: `f` has weight `≥ s` on `C₀⁻ = [u_in, 0)`: `|f(u)| ≲ |u|^s`. -/
def HasWeight (uIn s : ℝ) (f : ℝ → ℝ) : Prop := ∃ C, ∀ u ∈ Ico uIn 0, |f u| ≤ C * |u| ^ s

/-- Graph node B0-WEIGHT: weights add under products. -/
theorem b0Weight_mul {uIn s t : ℝ} {f g : ℝ → ℝ} (hf : HasWeight uIn s f)
    (hg : HasWeight uIn t g) : HasWeight uIn (s + t) (fun u => f u * g u) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A * B, fun u hu => WB.mul hu.2.ne (hA u hu) (hB u hu) rfl⟩

/-- Graph node B0-WEIGHT: since `|u| < 1`, a sum has the
minimum weight of its terms. -/
theorem b0Weight_add {uIn s t : ℝ} (huIn : -1 ≤ uIn) {f g : ℝ → ℝ} (hf : HasWeight uIn s f)
    (hg : HasWeight uIn t g) : HasWeight uIn (min s t) (fun u => f u + g u) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A + B, fun u hu => ?_⟩
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg hu.2]; linarith [hu.1]
  exact WB.add_min hu.2.ne hu1 (hA u hu) (hB u hu)

/-! ### The data on `C₀⁻` -/

/--: the values on `C₀⁻` (functions of `u`) of the partials entering
(F1)–(F5). Naming: `rUV` is `∂_u∂_V r`, `phiVVV` is `∂_V³φ`, `ell` is `ℓ = log Ω̄²`,
`Om` is `Ω̄²`, `OmVV` is `∂_V²Ω̄²`, and so on. -/
structure C0Jet where
  r : ℝ → ℝ
  rU : ℝ → ℝ
  rV : ℝ → ℝ
  rVV : ℝ → ℝ
  rVVV : ℝ → ℝ
  rUV : ℝ → ℝ
  rUVV : ℝ → ℝ
  rUVVV : ℝ → ℝ
  rUVVVV : ℝ → ℝ
  phiU : ℝ → ℝ
  phiV : ℝ → ℝ
  phiVV : ℝ → ℝ
  phiVVV : ℝ → ℝ
  phiUV : ℝ → ℝ
  phiUVV : ℝ → ℝ
  phiUVVV : ℝ → ℝ
  ellV : ℝ → ℝ
  ellVV : ℝ → ℝ
  ellVVV : ℝ → ℝ
  ellUVV : ℝ → ℝ
  ellUVVV : ℝ → ℝ
  Om : ℝ → ℝ
  OmV : ℝ → ℝ
  OmVV : ℝ → ℝ
  OmVVV : ℝ → ℝ

/--: weight `1 + b w - a` of `∂_u^a ∂_V^b r`. -/
def wtR (w : ℝ) (a b : ℕ) : ℝ := 1 + (b : ℝ) * w - (a : ℝ)

/--: weight `b w - a` of `∂_u^a ∂_V^b φ` and `∂_u^a ∂_V^b ℓ` (`a + b ≥ 1`). -/
def wtPhi (w : ℝ) (a b : ℕ) : ℝ := (b : ℝ) * w - (a : ℝ)

/--: weight `(w - 1) + b w` of `∂_V^b Ω̄²`. -/
def wtOm (w : ℝ) (b : ℕ) : ℝ := (w - 1) + (b : ℝ) * w

/--: the base bounds on `C₀⁻`, with the weights of the table
(L.256–L.262) and one constant `C0`, and the lower bound `r(u,0) ≥ |u|/2`. -/
structure C0Jet.BaseBounds (J : C0Jet) (uIn w C0 : ℝ) : Prop where
  r_bd : ∀ u ∈ Ico uIn 0, |J.r u| ≤ C0 * |u| ^ wtR w 0 0
  rU_bd : ∀ u ∈ Ico uIn 0, |J.rU u| ≤ C0 * |u| ^ wtR w 1 0
  rV_bd : ∀ u ∈ Ico uIn 0, |J.rV u| ≤ C0 * |u| ^ wtR w 0 1
  rVV_bd : ∀ u ∈ Ico uIn 0, |J.rVV u| ≤ C0 * |u| ^ wtR w 0 2
  rVVV_bd : ∀ u ∈ Ico uIn 0, |J.rVVV u| ≤ C0 * |u| ^ wtR w 0 3
  rUV_bd : ∀ u ∈ Ico uIn 0, |J.rUV u| ≤ C0 * |u| ^ wtR w 1 1
  rUVV_bd : ∀ u ∈ Ico uIn 0, |J.rUVV u| ≤ C0 * |u| ^ wtR w 1 2
  phiU_bd : ∀ u ∈ Ico uIn 0, |J.phiU u| ≤ C0 * |u| ^ wtPhi w 1 0
  phiV_bd : ∀ u ∈ Ico uIn 0, |J.phiV u| ≤ C0 * |u| ^ wtPhi w 0 1
  phiVV_bd : ∀ u ∈ Ico uIn 0, |J.phiVV u| ≤ C0 * |u| ^ wtPhi w 0 2
  phiVVV_bd : ∀ u ∈ Ico uIn 0, |J.phiVVV u| ≤ C0 * |u| ^ wtPhi w 0 3
  phiUV_bd : ∀ u ∈ Ico uIn 0, |J.phiUV u| ≤ C0 * |u| ^ wtPhi w 1 1
  phiUVV_bd : ∀ u ∈ Ico uIn 0, |J.phiUVV u| ≤ C0 * |u| ^ wtPhi w 1 2
  ellV_bd : ∀ u ∈ Ico uIn 0, |J.ellV u| ≤ C0 * |u| ^ wtPhi w 0 1
  ellVV_bd : ∀ u ∈ Ico uIn 0, |J.ellVV u| ≤ C0 * |u| ^ wtPhi w 0 2
  ellVVV_bd : ∀ u ∈ Ico uIn 0, |J.ellVVV u| ≤ C0 * |u| ^ wtPhi w 0 3
  Om_bd : ∀ u ∈ Ico uIn 0, |J.Om u| ≤ C0 * |u| ^ wtOm w 0
  r_lower : ∀ u ∈ Ico uIn 0, |u| / 2 ≤ J.r u

/--: `N := ∂_u r ∂_Vφ + ∂_V r ∂_uφ`. -/
def C0Jet.N (J : C0Jet) (u : ℝ) : ℝ := J.rU u * J.phiV u + J.rV u * J.phiU u

/--: `∂_V N`. -/
def C0Jet.N1 (J : C0Jet) (u : ℝ) : ℝ :=
  J.rUV u * J.phiV u + J.rU u * J.phiVV u + J.rVV u * J.phiU u + J.rV u * J.phiUV u

/--: `∂_V² N`. -/
def C0Jet.N2 (J : C0Jet) (u : ℝ) : ℝ :=
  J.rUVV u * J.phiV u + 2 * J.rUV u * J.phiVV u + J.rU u * J.phiVVV u + J.rVVV u * J.phiU u +
    2 * J.rVV u * J.phiUV u + J.rV u * J.phiUVV u

/--: `M := 1/(2r)`. -/
noncomputable def C0Jet.M (J : C0Jet) (u : ℝ) : ℝ := 1 / (2 * J.r u)

/--: `∂_V M = -∂_V r/(2r²)`. -/
noncomputable def C0Jet.M1 (J : C0Jet) (u : ℝ) : ℝ := -J.rV u / (2 * J.r u ^ 2)

/--: `∂_V² M = -∂_V² r/(2r²) + (∂_V r)²/r³`. -/
noncomputable def C0Jet.M2 (J : C0Jet) (u : ℝ) : ℝ :=
  -J.rVV u / (2 * J.r u ^ 2) + J.rV u ^ 2 / J.r u ^ 3

/--, right side of (F1): `-(∂_V²N·M + 2∂_VN·∂_VM + N·∂_V²M)`. -/
noncomputable def C0Jet.rhsF1 (J : C0Jet) (u : ℝ) : ℝ :=
  -(J.N2 u * J.M u + 2 * J.N1 u * J.M1 u + J.N u * J.M2 u)

/--, right side of (F2): `-∂_u∂_Vφ ∂_Vφ - ∂_uφ ∂_V²φ + (Λ/2)Ω̄² ∂_Vℓ`. -/
noncomputable def C0Jet.rhsF2 (J : C0Jet) (Λ u : ℝ) : ℝ :=
  -J.phiUV u * J.phiV u - J.phiU u * J.phiVV u + Λ / 2 * J.Om u * J.ellV u

/--, right side of (F3). -/
noncomputable def C0Jet.rhsF3 (J : C0Jet) (Λ u : ℝ) : ℝ :=
  -J.phiUVV u * J.phiV u - 2 * J.phiUV u * J.phiVV u - J.phiU u * J.phiVVV u +
    Λ / 2 * J.Om u * (J.ellVV u + J.ellV u ^ 2)

/--, right side of (F4): `(Λ/2)[∂_V²Ω̄² r + 2∂_VΩ̄² ∂_V r + Ω̄² ∂_V²r]`. -/
noncomputable def C0Jet.rhsF4 (J : C0Jet) (Λ u : ℝ) : ℝ :=
  Λ / 2 * (J.OmVV u * J.r u + 2 * J.OmV u * J.rV u + J.Om u * J.rVV u)

/--, right side of (F5): `(Λ/2) Σ_{a=0}^{3} C(3,a) ∂_V^aΩ̄² ∂_V^{3-a} r`. -/
noncomputable def C0Jet.rhsF5 (J : C0Jet) (Λ u : ℝ) : ℝ :=
  Λ / 2 * (J.Om u * J.rVVV u + 3 * J.OmV u * J.rVV u + 3 * J.OmVV u * J.rV u +
    J.OmVVV u * J.r u)

/--: the formulas (F1)–(F5) on `C₀⁻`, with the expressions of
`∂_V^a Ω̄²` through `ℓ` (L.244–L.247). -/
structure C0Jet.Formulas (J : C0Jet) (Λ uIn : ℝ) : Prop where
  f1 : ∀ u ∈ Ico uIn 0, J.phiUVVV u = J.rhsF1 u
  f2 : ∀ u ∈ Ico uIn 0, J.ellUVV u = J.rhsF2 Λ u
  f3 : ∀ u ∈ Ico uIn 0, J.ellUVVV u = J.rhsF3 Λ u
  f4 : ∀ u ∈ Ico uIn 0, J.rUVVV u = J.rhsF4 Λ u
  f5 : ∀ u ∈ Ico uIn 0, J.rUVVVV u = J.rhsF5 Λ u
  omV : ∀ u ∈ Ico uIn 0, J.OmV u = J.Om u * J.ellV u
  omVV : ∀ u ∈ Ico uIn 0, J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2)
  omVVV : ∀ u ∈ Ico uIn 0,
    J.OmVVV u = J.Om u * (J.ellVVV u + 3 * J.ellVV u * J.ellV u + J.ellV u ^ 3)

/-! ### Each right-hand side carries the target weight -/

section RHS

variable {J : C0Jet} {uIn w C0 u : ℝ}

/-- The base bounds at a point, with the weights simplified. -/
structure PtBase (J : C0Jet) (w C0 u : ℝ) : Prop where
  r : WB C0 1 u (J.r u)
  rU : WB C0 0 u (J.rU u)
  rV : WB C0 (1 + w) u (J.rV u)
  rVV : WB C0 (1 + 2 * w) u (J.rVV u)
  rVVV : WB C0 (1 + 3 * w) u (J.rVVV u)
  rUV : WB C0 w u (J.rUV u)
  rUVV : WB C0 (2 * w) u (J.rUVV u)
  phiU : WB C0 (-1) u (J.phiU u)
  phiV : WB C0 w u (J.phiV u)
  phiVV : WB C0 (2 * w) u (J.phiVV u)
  phiVVV : WB C0 (3 * w) u (J.phiVVV u)
  phiUV : WB C0 (w - 1) u (J.phiUV u)
  phiUVV : WB C0 (2 * w - 1) u (J.phiUVV u)
  ellV : WB C0 w u (J.ellV u)
  ellVV : WB C0 (2 * w) u (J.ellVV u)
  ellVVV : WB C0 (3 * w) u (J.ellVVV u)
  Om : WB C0 (w - 1) u (J.Om u)
  rinv : WB 2 (-1) u (J.r u)⁻¹

lemma C0Jet.BaseBounds.pt (hb : J.BaseBounds uIn w C0) (hu : u ∈ Ico uIn 0) : PtBase J w C0 u where
  r := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.r_bd u hu))
  rU := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rU_bd u hu))
  rV := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rV_bd u hu))
  rVV := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rVV_bd u hu))
  rVVV := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rVVV_bd u hu))
  rUV := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rUV_bd u hu))
  rUVV := WB.exp_eq (by unfold wtR; push_cast; ring) (WB.of_le (hb.rUVV_bd u hu))
  phiU := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiU_bd u hu))
  phiV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiV_bd u hu))
  phiVV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiVV_bd u hu))
  phiVVV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiVVV_bd u hu))
  phiUV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiUV_bd u hu))
  phiUVV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.phiUVV_bd u hu))
  ellV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.ellV_bd u hu))
  ellVV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.ellVV_bd u hu))
  ellVVV := WB.exp_eq (by unfold wtPhi; push_cast; ring) (WB.of_le (hb.ellVVV_bd u hu))
  Om := WB.exp_eq (by unfold wtOm; push_cast; ring) (WB.of_le (hb.Om_bd u hu))
  rinv := WB.inv_of_lower hu.2.ne (hb.r_lower u hu)

/-- Graph node B0-WEIGHT, (F1): every term of the right
side of (F1) has weight `3w - 1` (`∂_V²N` has weight `3w`, `∂_VN` `2w`, `N` `w`, `M` `-1`,
`∂_VM` `w - 1`, `∂_V²M` `2w - 1`). The constant depends only on `C0`. -/
theorem rhsF1_weight (w C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    ∀ u ∈ Ico uIn 0, WB C (3 * w - 1) u (J.rhsF1 u) := by
  refine ⟨?C, fun uIn J hb u hu => ?_⟩
  rotate_left
  have h := hb.pt hu
  have hu0 : u ≠ 0 := hu.2.ne
  have wN : WB _ w u (J.N u) :=
    (h.rU.mul hu0 h.phiV (by ring)).add (h.rV.mul hu0 h.phiU (by ring))
  have wN1 : WB _ (2 * w) u (J.N1 u) :=
    (((h.rUV.mul hu0 h.phiV (by ring)).add (h.rU.mul hu0 h.phiVV (by ring))).add
      (h.rVV.mul hu0 h.phiU (by ring))).add (h.rV.mul hu0 h.phiUV (by ring))
  have wN2 : WB _ (3 * w) u (J.N2 u) :=
    (((((h.rUVV.mul hu0 h.phiV (by ring)).add ((h.rUV.smul 2).mul hu0 h.phiVV (by ring))).add
      (h.rU.mul hu0 h.phiVVV (by ring))).add (h.rVVV.mul hu0 h.phiU (by ring))).add
      ((h.rVV.smul 2).mul hu0 h.phiUV (by ring))).add (h.rV.mul hu0 h.phiUVV (by ring))
  have wM : WB _ (-1) u (J.M u) :=
    WB.of_eq (by unfold C0Jet.M; ring) (h.rinv.smul (1 / 2))
  have wM1 : WB _ (w - 1) u (J.M1 u) :=
    WB.of_eq (by unfold C0Jet.M1; ring)
      ((h.rV.mul hu0 (h.rinv.mul hu0 h.rinv rfl) (by ring)).smul (-1 / 2))
  have wM2 : WB _ (2 * w - 1) u (J.M2 u) :=
    WB.of_eq (by unfold C0Jet.M2; ring)
      (((h.rVV.mul hu0 (h.rinv.mul hu0 h.rinv rfl) (by ring)).smul (-1 / 2)).add
        ((h.rV.mul hu0 h.rV rfl).mul hu0 ((h.rinv.mul hu0 h.rinv rfl).mul hu0 h.rinv rfl)
          (by ring)))
  unfold C0Jet.rhsF1
  have t1 : WB _ (3 * w - 1) u (J.N2 u * J.M u) := wN2.mul hu0 wM (by ring)
  have t2 : WB _ (3 * w - 1) u (2 * J.N1 u * J.M1 u) := (wN1.smul 2).mul hu0 wM1 (by ring)
  have t3 : WB _ (3 * w - 1) u (J.N u * J.M2 u) := wN.mul hu0 wM2 (by ring)
  have t := WB.neg ((t1.add t2).add t3)
  exact t

/-- Graph node B0-WEIGHT, (F2): every term of the right
side of (F2) has weight `2w - 1`, including the `Λ`-term. -/
theorem rhsF2_weight (w Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    ∀ u ∈ Ico uIn 0, WB C (2 * w - 1) u (J.rhsF2 Λ u) := by
  refine ⟨?C, fun uIn J hb u hu => ?_⟩
  rotate_left
  have h := hb.pt hu
  have hu0 : u ≠ 0 := hu.2.ne
  unfold C0Jet.rhsF2
  have t1 : WB _ (2 * w - 1) u (-J.phiUV u * J.phiV u) := h.phiUV.neg.mul hu0 h.phiV (by ring)
  have t2 : WB _ (2 * w - 1) u (J.phiU u * J.phiVV u) := h.phiU.mul hu0 h.phiVV (by ring)
  have t3 : WB _ (2 * w - 1) u (Λ / 2 * J.Om u * J.ellV u) :=
    (h.Om.smul (Λ / 2)).mul hu0 h.ellV (by ring)
  exact (t1.sub t2).add t3

/-- Graph node B0-WEIGHT, (F3): every term of the right
side of (F3) has weight `3w - 1`, including the `Λ`-term. -/
theorem rhsF3_weight (w Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    ∀ u ∈ Ico uIn 0, WB C (3 * w - 1) u (J.rhsF3 Λ u) := by
  refine ⟨?C, fun uIn J hb u hu => ?_⟩
  rotate_left
  have h := hb.pt hu
  have hu0 : u ≠ 0 := hu.2.ne
  have wEll2 : WB _ (2 * w) u (J.ellV u ^ 2) :=
    WB.of_eq (pow_two _) (h.ellV.mul hu0 h.ellV (by ring))
  unfold C0Jet.rhsF3
  have t1 : WB _ (3 * w - 1) u (-J.phiUVV u * J.phiV u) :=
    h.phiUVV.neg.mul hu0 h.phiV (by ring)
  have t2 : WB _ (3 * w - 1) u (2 * J.phiUV u * J.phiVV u) :=
    (h.phiUV.smul 2).mul hu0 h.phiVV (by ring)
  have t3 : WB _ (3 * w - 1) u (J.phiU u * J.phiVVV u) := h.phiU.mul hu0 h.phiVVV (by ring)
  have t4 : WB _ (3 * w - 1) u (Λ / 2 * J.Om u * (J.ellVV u + J.ellV u ^ 2)) :=
    (h.Om.smul (Λ / 2)).mul hu0 (h.ellVV.add wEll2) (by ring)
  exact ((t1.sub t2).sub t3).add t4

/-- Graph node B0-WEIGHT, (F4): every term of the right
side of (F4) has weight `3w`, using the weights `(w - 1) + a w` of `∂_V^a Ω̄²` (L.260) obtained
from their expressions through `ℓ` (L.244–L.247). -/
theorem rhsF4_weight (w Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    J.Formulas Λ uIn → ∀ u ∈ Ico uIn 0, WB C (3 * w) u (J.rhsF4 Λ u) := by
  refine ⟨?C, fun uIn J hb hf u hu => ?_⟩
  rotate_left
  have h := hb.pt hu
  have hu0 : u ≠ 0 := hu.2.ne
  have wEll2 : WB _ (2 * w) u (J.ellV u ^ 2) :=
    WB.of_eq (pow_two _) (h.ellV.mul hu0 h.ellV (by ring))
  have w1 : WB _ (2 * w - 1) u (J.OmV u) :=
    WB.of_eq (hf.omV u hu) (h.Om.mul hu0 h.ellV (by ring))
  have w2 : WB _ (3 * w - 1) u (J.OmVV u) :=
    WB.of_eq (hf.omVV u hu) (h.Om.mul hu0 (h.ellVV.add wEll2) (by ring))
  unfold C0Jet.rhsF4
  have t1 : WB _ (3 * w) u (J.OmVV u * J.r u) := w2.mul hu0 h.r (by ring)
  have t2 : WB _ (3 * w) u (2 * J.OmV u * J.rV u) := (w1.smul 2).mul hu0 h.rV (by ring)
  have t3 : WB _ (3 * w) u (J.Om u * J.rVV u) := h.Om.mul hu0 h.rVV (by ring)
  exact ((t1.add t2).add t3).smul (Λ / 2)

/-- Graph node B0-WEIGHT, (F5): every term of the right
side of (F5) has weight `4w`, using the weights `(w - 1) + a w` of `∂_V^a Ω̄²` (L.260) obtained
from their expressions through `ℓ` (L.244–L.247). -/
theorem rhsF5_weight (w Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    J.Formulas Λ uIn → ∀ u ∈ Ico uIn 0, WB C (4 * w) u (J.rhsF5 Λ u) := by
  refine ⟨?C, fun uIn J hb hf u hu => ?_⟩
  rotate_left
  have h := hb.pt hu
  have hu0 : u ≠ 0 := hu.2.ne
  have wEll2 : WB _ (2 * w) u (J.ellV u ^ 2) :=
    WB.of_eq (pow_two _) (h.ellV.mul hu0 h.ellV (by ring))
  have wEll3 : WB _ (3 * w) u (J.ellV u ^ 3) :=
    WB.of_eq (by ring) ((h.ellV.mul hu0 h.ellV rfl).mul hu0 h.ellV (by ring))
  have w1 : WB _ (2 * w - 1) u (J.OmV u) :=
    WB.of_eq (hf.omV u hu) (h.Om.mul hu0 h.ellV (by ring))
  have w2 : WB _ (3 * w - 1) u (J.OmVV u) :=
    WB.of_eq (hf.omVV u hu) (h.Om.mul hu0 (h.ellVV.add wEll2) (by ring))
  have w3 : WB _ (4 * w - 1) u (J.OmVVV u) :=
    WB.of_eq (hf.omVVV u hu) (h.Om.mul hu0
      ((h.ellVVV.add ((h.ellVV.smul 3).mul hu0 h.ellV (by ring))).add wEll3) (by ring))
  unfold C0Jet.rhsF5
  have t1 : WB _ (4 * w) u (J.Om u * J.rVVV u) := h.Om.mul hu0 h.rVVV (by ring)
  have t2 : WB _ (4 * w) u (3 * J.OmV u * J.rVV u) := (w1.smul 3).mul hu0 h.rVV (by ring)
  have t3 : WB _ (4 * w) u (3 * J.OmVV u * J.rV u) := (w2.smul 3).mul hu0 h.rV (by ring)
  have t4 : WB _ (4 * w) u (J.OmVVV u * J.r u) := w3.mul hu0 h.r (by ring)
  exact (((t1.add t2).add t3).add t4).smul (Λ / 2)

end RHS

/-! ### B0-WEIGHT -/

/-- Graph node B0-WEIGHT: with the weights of the table
(`∂_u^a∂_V^b r`: `1 + bw - a`; `∂_u^a∂_V^b φ`, `∂_u^a∂_V^b ℓ`: `bw - a`; `Ω̄²`: `w - 1`) as base
bounds with constant `C0` on `C₀⁻ = [u_in, 0)`, and `r(u,0) ≥ |u|/2`, every term of (F1)–(F5)
carries the target weight, hence
`|∂_u∂_V³φ| ≲ |u|^{3w-1}`, `|∂_u∂_V^jℓ| ≲ |u|^{jw-1}` (`j = 2, 3`),
`|∂_u∂_V^i r| ≲ |u|^{iw}` (`i = 3, 4`).
The implied constant `C` depends only on `C0` and `Λ` (it is chosen before `u_in` and the data).
The weight `w` is arbitrary here; the node's `w = c² + 1` is `b0Weight_cSq`. -/
theorem b0Weight (w Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet), J.BaseBounds uIn w C0 →
    J.Formulas Λ uIn → ∀ u ∈ Ico uIn 0,
      |J.phiUVVV u| ≤ C * |u| ^ (3 * w - 1) ∧
      |J.ellUVV u| ≤ C * |u| ^ (2 * w - 1) ∧
      |J.ellUVVV u| ≤ C * |u| ^ (3 * w - 1) ∧
      |J.rUVVV u| ≤ C * |u| ^ (3 * w) ∧
      |J.rUVVVV u| ≤ C * |u| ^ (4 * w) := by
  obtain ⟨C1, h1⟩ := rhsF1_weight w C0
  obtain ⟨C2, h2⟩ := rhsF2_weight w Λ C0
  obtain ⟨C3, h3⟩ := rhsF3_weight w Λ C0
  obtain ⟨C4, h4⟩ := rhsF4_weight w Λ C0
  obtain ⟨C5, h5⟩ := rhsF5_weight w Λ C0
  refine ⟨max C1 (max C2 (max C3 (max C4 C5))), fun uIn J hb hf u hu => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hf.f1 u hu]
    exact (h1 uIn J hb u hu).const_le (le_max_left _ _)
  · rw [hf.f2 u hu]
    exact (h2 uIn J hb u hu).const_le (le_max_of_le_right (le_max_left _ _))
  · rw [hf.f3 u hu]
    exact (h3 uIn J hb u hu).const_le
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · rw [hf.f4 u hu]
    exact (h4 uIn J hb hf u hu).const_le
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  · rw [hf.f5 u hu]
    exact (h5 uIn J hb hf u hu).const_le
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

/-- Graph node B0-WEIGHT, at the node's weight
`w = c² + 1` (`c² = (2n-1)/(2n)`, `Elem.b0c`): the derived bounds of `b0Weight`. The implied
constant depends only on the base constant `C0` and `Λ`. -/
theorem b0Weight_cSq (n : ℕ) (Λ C0 : ℝ) : ∃ C, ∀ (uIn : ℝ) (J : C0Jet),
    J.BaseBounds uIn (Elem.b0c n ^ 2 + 1) C0 → J.Formulas Λ uIn → ∀ u ∈ Ico uIn 0,
      |J.phiUVVV u| ≤ C * |u| ^ (3 * (Elem.b0c n ^ 2 + 1) - 1) ∧
      |J.ellUVV u| ≤ C * |u| ^ (2 * (Elem.b0c n ^ 2 + 1) - 1) ∧
      |J.ellUVVV u| ≤ C * |u| ^ (3 * (Elem.b0c n ^ 2 + 1) - 1) ∧
      |J.rUVVV u| ≤ C * |u| ^ (3 * (Elem.b0c n ^ 2 + 1)) ∧
      |J.rUVVVV u| ≤ C * |u| ^ (4 * (Elem.b0c n ^ 2 + 1)) :=
  b0Weight (Elem.b0c n ^ 2 + 1) Λ C0

end B0
end CriticalCollapse
