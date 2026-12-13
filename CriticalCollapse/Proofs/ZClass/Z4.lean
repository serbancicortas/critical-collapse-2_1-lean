module

public import CriticalCollapse.Proofs.ZClass.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# C3X-Z4: gluing over at most three closed convex pieces

The node as written (`Ω = ⋃_{i≤3} Ω_i ⊂ Δ`, `Δ` convex, `Ω_i` closed convex) is **false**:
`c3xZ4_counterexample` gives two disjoint closed convex pieces (single points) on which `⟨f⟩`
vanishes while `⟨f⟩_Ω > 0`. The proof in the source (L.154) uses that the segment `[x,y]` lies in
`⋃ Ω_i`, i.e. that `Ω` itself is convex (in every consumer, `Ω` is the convex set `Δ`:, ). `c3xZ4_gluing_of_convex` proves the
statement with that missing hypothesis, with the stated factor `6`.
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal
open Set

/-! ### A chain lemma on `[0,1]` -/

/-- "`a` and `b` lie in a common piece". -/
def SamePiece (A B C : Set ℝ) (a b : ℝ) : Prop :=
  (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) ∨ (a ∈ C ∧ b ∈ C)

lemma chain_core (P Q R : Set ℝ) (hP : IsClosed P) (hQ : IsClosed Q) (hR : IsClosed R)
    (hPo : P.OrdConnected) (hPs : P ⊆ Icc 0 1) (hQs : Q ⊆ Icc 0 1)
    (hcov : Icc (0 : ℝ) 1 ⊆ P ∪ Q ∪ R) (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ Q) :
    ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧ (0 ∈ P ∧ τ₁ ∈ P) ∧
      ((τ₁ ∈ P ∧ τ₂ ∈ P) ∨ (τ₁ ∈ Q ∧ τ₂ ∈ Q) ∨ (τ₁ ∈ R ∧ τ₂ ∈ R)) ∧ (τ₂ ∈ Q ∧ 1 ∈ Q) := by
  have hPb : BddAbove P := ⟨1, fun x hx => (hPs hx).2⟩
  have hQb : BddBelow Q := ⟨0, fun x hx => (hQs hx).1⟩
  set b := sSup P with hb
  set a := sInf Q with ha
  have hbP : b ∈ P := hP.csSup_mem ⟨0, h0⟩ hPb
  have haQ : a ∈ Q := hQ.csInf_mem ⟨1, h1⟩ hQb
  have hb0 : 0 ≤ b := (hPs hbP).1
  have ha1 : a ≤ 1 := (hQs haQ).2
  have ha0 : 0 ≤ a := (hQs haQ).1
  rcases le_or_gt a b with hab | hab
  · have haP : a ∈ P := hPo.out h0 hbP ⟨ha0, hab⟩
    exact ⟨a, a, ha0, le_rfl, ha1, ⟨h0, haP⟩, Or.inl ⟨haP, haP⟩, ⟨haQ, h1⟩⟩
  · have hIoo : Ioo b a ⊆ R := by
      intro τ hτ
      have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rcases hcov hτI with (hτP | hτQ) | hτR
      · exact absurd (le_csSup hPb hτP) (not_le.2 hτ.1)
      · exact absurd (csInf_le hQb hτQ) (not_le.2 hτ.2)
      · exact hτR
    have hIcc : Icc b a ⊆ R := by
      rw [← closure_Ioo hab.ne]; exact closure_minimal hIoo hR
    exact ⟨b, a, hb0, hab.le, ha1, ⟨h0, hbP⟩,
      Or.inr (Or.inr ⟨hIcc ⟨le_rfl, hab.le⟩, hIcc ⟨hab.le, le_rfl⟩⟩), ⟨haQ, h1⟩⟩

/-- Three closed order-connected sets covering `[0,1]` give a chain `0 ≤ τ₁ ≤ τ₂ ≤ 1` whose
consecutive points lie in common pieces. -/
lemma chain3 (A B C : Set ℝ) (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hAo : A.OrdConnected) (hBo : B.OrdConnected) (hCo : C.OrdConnected)
    (hAs : A ⊆ Icc 0 1) (hBs : B ⊆ Icc 0 1) (hCs : C ⊆ Icc 0 1)
    (hcov : Icc (0 : ℝ) 1 ⊆ A ∪ B ∪ C) :
    ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧ SamePiece A B C 0 τ₁ ∧ SamePiece A B C τ₁ τ₂ ∧
      SamePiece A B C τ₂ 1 := by
  have h0 := hcov ⟨le_rfl, zero_le_one⟩
  have h1 := hcov ⟨zero_le_one, le_rfl⟩
  have triv : ∀ X : Set ℝ, (0 : ℝ) ∈ X → (1 : ℝ) ∈ X →
      SamePiece A B C 0 0 → SamePiece A B C 0 1 →
      ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧ SamePiece A B C 0 τ₁ ∧
        SamePiece A B C τ₁ τ₂ ∧ SamePiece A B C τ₂ 1 :=
    fun _ _ _ h00 h01 => ⟨0, 0, le_rfl, le_rfl, zero_le_one, h00, h00, h01⟩
  unfold SamePiece at *
  rcases h0 with (h0A | h0B) | h0C <;> rcases h1 with (h1A | h1B) | h1C
  · exact triv A h0A h1A (by tauto) (by tauto)
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core A B C hA hB hC hAo hAs hBs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0A h1B
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core A C B hA hC hB hAo hAs hCs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0A h1C
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core B A C hB hA hC hBo hBs hAs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0B h1A
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · exact triv B h0B h1B (by tauto) (by tauto)
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core B C A hB hC hA hBo hBs hCs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0B h1C
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core C A B hC hA hB hCo hCs hAs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0C h1A
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ :=
      chain_core C B A hC hB hA hCo hCs hBs (by intro x hx; have := hcov hx; simp only [mem_union] at this ⊢; tauto) h0C h1B
    exact ⟨τ₁, τ₂, a1, a2, a3, by tauto, by tauto, by tauto⟩
  · exact triv C h0C h1C (by tauto) (by tauto)

/-! ### Points on a segment -/

/-- The point `x + τ(y-x)`. -/
noncomputable def segPt (x y : ℝ × ℝ) (τ : ℝ) : ℝ × ℝ := x + τ • (y - x)

lemma segPt_zero (x y : ℝ × ℝ) : segPt x y 0 = x := by simp [segPt]

lemma segPt_one (x y : ℝ × ℝ) : segPt x y 1 = y := by simp [segPt]

lemma zDist_segPt (x y : ℝ × ℝ) (a b : ℝ) :
    zDist (segPt x y a) (segPt x y b) = |b - a| * zDist x y := by
  unfold zDist segPt
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  have : (x.1 + a * (y.1 - x.1) - (x.1 + b * (y.1 - x.1))) ^ 2
      + (x.2 + a * (y.2 - x.2) - (x.2 + b * (y.2 - x.2))) ^ 2
      = (b - a) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma segPt_fst_ge (x y : ℝ × ℝ) {a : ℝ} (ha : 0 ≤ a) :
    x.1 - a * zDist x y ≤ (segPt x y a).1 := by
  unfold segPt
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  have h := abs_fst_sub_le_zDist x y
  have : -(a * zDist x y) ≤ a * (y.1 - x.1) := by
    have : |y.1 - x.1| ≤ zDist x y := by rw [abs_sub_comm]; exact h
    nlinarith [neg_abs_le (y.1 - x.1)]
  linarith

lemma segPt_preimage_ordConnected {x y : ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) :
    ({τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ S}).OrdConnected := by
  refine ⟨fun a ha b hb c hc => ⟨⟨le_trans ha.1.1 hc.1, le_trans hc.2 hb.1.2⟩, ?_⟩⟩
  rcases eq_or_lt_of_le (le_trans hc.1 hc.2) with hab | hab
  · have : c = a := le_antisymm (hab ▸ hc.2) hc.1
    rw [this]; exact ha.2
  · set θ := (c - a) / (b - a)
    have hθ : θ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hc.1]) (by linarith), ?_⟩
      rw [div_le_one (by linarith)]; linarith [hc.2]
    have hmem := hS.add_smul_sub_mem ha.2 hb.2 hθ
    have heq : segPt x y a + θ • (segPt x y b - segPt x y a) = segPt x y c := by
      unfold segPt
      have hba : b - a ≠ 0 := by linarith
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, θ] <;> field_simp <;> ring
    rw [heq] at hmem; exact hmem

lemma segPt_preimage_closed (x y : ℝ × ℝ) {S : Set (ℝ × ℝ)} (hS : IsClosed S) :
    IsClosed {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ S} := by
  have hc : Continuous (segPt x y) := by unfold segPt; fun_prop
  exact isClosed_Icc.inter (hS.preimage hc)

/-! ### The gluing estimate under the convexity of `Ω` -/

lemma sqrt_two_mul_sum_le {l₁ l₂ l₃ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (h₃ : 0 ≤ l₃)
    (hsum : l₁ + l₂ + l₃ = 1) :
    Real.sqrt 2 * (Real.sqrt l₁ + Real.sqrt l₂ + Real.sqrt l₃) ≤ 3 := by
  have e1 := Real.sq_sqrt h₁
  have e2 := Real.sq_sqrt h₂
  have e3 := Real.sq_sqrt h₃
  have e4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs1 := Real.sqrt_nonneg l₁
  have hs2 := Real.sqrt_nonneg l₂
  have hs3 := Real.sqrt_nonneg l₃
  have hs4 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2 * (Real.sqrt l₁ + Real.sqrt l₂ + Real.sqrt l₃)) ^ 2 ≤ 3 ^ 2 := by
    have : (Real.sqrt 2 * (Real.sqrt l₁ + Real.sqrt l₂ + Real.sqrt l₃)) ^ 2
        = 2 * (Real.sqrt l₁ + Real.sqrt l₂ + Real.sqrt l₃) ^ 2 := by
      rw [mul_pow, e4]
    rw [this]
    nlinarith [sq_nonneg (Real.sqrt l₁ - Real.sqrt l₂), sq_nonneg (Real.sqrt l₂ - Real.sqrt l₃),
      sq_nonneg (Real.sqrt l₁ - Real.sqrt l₃)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 hsq

/-- C3X-Z4 with the hypothesis "`Ω` convex" that the source proof uses:
for closed convex `Ω₁, Ω₂, Ω₃` whose union `Ω` is convex, `⟨f⟩_Ω ≤ 6 max_i ⟨f⟩_{Ω_i}`.
NOTE: this is *not* the graph node C3X-Z4 as written (which omits the convexity of `Ω` and is
false, see `c3xZ4_counterexample`); it is the statement the source's proof and all consumers use
(there `Ω = Δ`). -/
theorem c3xZ4_gluing_of_convex (α : ℝ) (hα : 1 / 2 < α)
    (Ω₁ Ω₂ Ω₃ : Set (ℝ × ℝ)) (h₁ : IsClosed Ω₁) (h₂ : IsClosed Ω₂) (h₃ : IsClosed Ω₃)
    (c₁ : Convex ℝ Ω₁) (c₂ : Convex ℝ Ω₂) (c₃ : Convex ℝ Ω₃)
    (hΩ : Convex ℝ (Ω₁ ∪ Ω₂ ∪ Ω₃)) (f : ℝ × ℝ → ℝ) :
    zSemi α (Ω₁ ∪ Ω₂ ∪ Ω₃) f
      ≤ 6 * max (zSemi α Ω₁ f) (max (zSemi α Ω₂ f) (zSemi α Ω₃ f)) := by
  set M := max (zSemi α Ω₁ f) (max (zSemi α Ω₂ f) (zSemi α Ω₃ f)) with hM
  by_cases hMt : M = ⊤
  · rw [hMt, ENNReal.mul_top (by norm_num)]; exact le_top
  set β := α - 1 / 2 with hβ
  set m := M.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  -- piecewise real bounds
  have piece : ∀ S : Set (ℝ × ℝ), zSemi α S f ≤ M →
      (∀ u ∈ S, ∀ v ∈ S, |f u - f v| ≤ m * zDist u v ^ β) ∧
      (∀ u ∈ S, ∀ v ∈ S, 0 < zDist u v → zDist u v ≤ u.1 / 2 →
        u.1 ^ (1 / 2 : ℝ) * |f u - f v| ≤ m * zDist u v ^ α) := by
    intro S hS
    have hSf : zSemi α S f ≠ ⊤ := ne_top_of_le_ne_top hMt hS
    have hHf : holderSemi β S f ≠ ⊤ := ne_top_of_le_ne_top hSf le_self_add
    have hWf : weightedSemi α S f ≠ ⊤ := ne_top_of_le_ne_top hSf le_add_self
    have hHm : (holderSemi β S f).toReal ≤ m :=
      ENNReal.toReal_mono hMt (le_self_add.trans hS)
    have hWm : (weightedSemi α S f).toReal ≤ m :=
      ENNReal.toReal_mono hMt (le_add_self.trans hS)
    refine ⟨fun u hu v hv => ?_, fun u hu v hv hd hdl => ?_⟩
    · exact (abs_sub_le_holderSemi hHf hu hv).trans
        (mul_le_mul_of_nonneg_right hHm (Real.rpow_nonneg (zDist_nonneg _ _) _))
    · exact (weighted_le_weightedSemi hWf hu hv hd hdl).trans
        (mul_le_mul_of_nonneg_right hWm (Real.rpow_nonneg (zDist_nonneg _ _) _))
  obtain ⟨p1H, p1W⟩ := piece Ω₁ (le_max_left _ _)
  obtain ⟨p2H, p2W⟩ := piece Ω₂ ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨p3H, p3W⟩ := piece Ω₃ ((le_max_right _ _).trans (le_max_right _ _))
  -- the chain along a segment of `Ω`
  have chain : ∀ x ∈ Ω₁ ∪ Ω₂ ∪ Ω₃, ∀ y ∈ Ω₁ ∪ Ω₂ ∪ Ω₃,
      ∃ τ₁ τ₂ : ℝ, 0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧ τ₂ ≤ 1 ∧
        (∀ a b, SamePiece {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₁}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₂}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₃} a b →
          ((segPt x y a ∈ Ω₁ ∧ segPt x y b ∈ Ω₁) ∨ (segPt x y a ∈ Ω₂ ∧ segPt x y b ∈ Ω₂) ∨
            (segPt x y a ∈ Ω₃ ∧ segPt x y b ∈ Ω₃))) ∧
        SamePiece {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₁}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₂}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₃} 0 τ₁ ∧
        SamePiece {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₁}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₂}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₃} τ₁ τ₂ ∧
        SamePiece {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₁}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₂}
          {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₃} τ₂ 1 := by
    intro x hx y hy
    have hcov : Icc (0 : ℝ) 1 ⊆ {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₁}
        ∪ {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₂}
        ∪ {τ | τ ∈ Icc (0 : ℝ) 1 ∧ segPt x y τ ∈ Ω₃} := by
      intro τ hτ
      have : segPt x y τ ∈ Ω₁ ∪ Ω₂ ∪ Ω₃ := hΩ.add_smul_sub_mem hx hy hτ
      rcases this with (h | h) | h
      · exact Or.inl (Or.inl ⟨hτ, h⟩)
      · exact Or.inl (Or.inr ⟨hτ, h⟩)
      · exact Or.inr ⟨hτ, h⟩
    obtain ⟨τ₁, τ₂, a1, a2, a3, a4, a5, a6⟩ := chain3 _ _ _
      (segPt_preimage_closed x y h₁) (segPt_preimage_closed x y h₂)
      (segPt_preimage_closed x y h₃)
      (segPt_preimage_ordConnected c₁) (segPt_preimage_ordConnected c₂)
      (segPt_preimage_ordConnected c₃)
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) hcov
    refine ⟨τ₁, τ₂, a1, a2, a3, ?_, a4, a5, a6⟩
    intro a b h
    unfold SamePiece at h
    simp only [Set.mem_ofPred_eq] at h
    tauto
  -- bounds for a pair in a common piece
  have pairH : ∀ u v : ℝ × ℝ, ((u ∈ Ω₁ ∧ v ∈ Ω₁) ∨ (u ∈ Ω₂ ∧ v ∈ Ω₂) ∨ (u ∈ Ω₃ ∧ v ∈ Ω₃)) →
      |f u - f v| ≤ m * zDist u v ^ β := by
    rintro u v (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact p1H u hu v hv
    · exact p2H u hu v hv
    · exact p3H u hu v hv
  have pairW : ∀ u v : ℝ × ℝ, ((u ∈ Ω₁ ∧ v ∈ Ω₁) ∨ (u ∈ Ω₂ ∧ v ∈ Ω₂) ∨ (u ∈ Ω₃ ∧ v ∈ Ω₃)) →
      0 < zDist u v → zDist u v ≤ u.1 / 2 →
      u.1 ^ (1 / 2 : ℝ) * |f u - f v| ≤ m * zDist u v ^ α := by
    rintro u v (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact p1W u hu v hv
    · exact p2W u hu v hv
    · exact p3W u hu v hv
  have hβ0 : 0 ≤ β := by linarith
  -- Hölder part: `[f]_{β,Ω} ≤ 3m`
  have hH : holderSemi β (Ω₁ ∪ Ω₂ ∪ Ω₃) f ≤ ENNReal.ofReal (3 * m) := by
    apply holderSemi_le_ofReal
    intro x hx y hy _
    obtain ⟨τ₁, τ₂, a1, a2, a3, hconv, s1, s2, s3⟩ := chain x hx y hy
    set d := zDist x y
    have seg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        ((segPt x y a ∈ Ω₁ ∧ segPt x y b ∈ Ω₁) ∨ (segPt x y a ∈ Ω₂ ∧ segPt x y b ∈ Ω₂) ∨
          (segPt x y a ∈ Ω₃ ∧ segPt x y b ∈ Ω₃)) →
        |f (segPt x y a) - f (segPt x y b)| ≤ m * d ^ β := by
      intro a b ha hab hb h
      refine (pairH _ _ h).trans (mul_le_mul_of_nonneg_left ?_ hm0)
      apply Real.rpow_le_rpow (zDist_nonneg _ _) _ hβ0
      rw [zDist_segPt, abs_of_nonneg (by linarith)]
      have := zDist_nonneg x y
      nlinarith
    have e1 := seg 0 τ₁ le_rfl a1 (by linarith) (hconv _ _ s1)
    have e2 := seg τ₁ τ₂ a1 a2 a3 (hconv _ _ s2)
    have e3 := seg τ₂ 1 (by linarith) a3 le_rfl (hconv _ _ s3)
    rw [segPt_zero] at e1; rw [segPt_one] at e3
    calc |f x - f y| ≤ |f x - f (segPt x y τ₁)| + |f (segPt x y τ₁) - f (segPt x y τ₂)|
          + |f (segPt x y τ₂) - f y| := by
          have := abs_sub_le (f x) (f (segPt x y τ₁)) (f y)
          have := abs_sub_le (f (segPt x y τ₁)) (f (segPt x y τ₂)) (f y)
          linarith
      _ ≤ 3 * m * d ^ β := by linarith
  -- weighted part: `[f]_{w,Ω} ≤ √6 m ≤ 3m`
  have hW : weightedSemi α (Ω₁ ∪ Ω₂ ∪ Ω₃) f ≤ ENNReal.ofReal (3 * m) := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hd hdle
    obtain ⟨τ₁, τ₂, a1, a2, a3, hconv, s1, s2, s3⟩ := chain x hx y hy
    set d := zDist x y
    have hx1 : 0 < x.1 := by linarith
    have hsx : 0 < x.1 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx1 _
    -- one piece `[a,b]` with base point `segPt a`
    have seg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        ((segPt x y a ∈ Ω₁ ∧ segPt x y b ∈ Ω₁) ∨ (segPt x y a ∈ Ω₂ ∧ segPt x y b ∈ Ω₂) ∨
          (segPt x y a ∈ Ω₃ ∧ segPt x y b ∈ Ω₃)) →
        x.1 ^ (1 / 2 : ℝ) * |f (segPt x y a) - f (segPt x y b)|
          ≤ Real.sqrt 2 * m * Real.sqrt (b - a) * d ^ α := by
      intro a b ha hab hb h
      have hdist : zDist (segPt x y a) (segPt x y b) = (b - a) * d := by
        rw [zDist_segPt, abs_of_nonneg (by linarith)]
      have hbase : x.1 - a * d ≤ (segPt x y a).1 := segPt_fst_ge x y ha
      have hbase2 : x.1 / 2 ≤ (segPt x y a).1 := by nlinarith
      have hrhs0 : 0 ≤ Real.sqrt 2 * m * Real.sqrt (b - a) * d ^ α := by
        have := Real.rpow_nonneg (zDist_nonneg x y) α
        positivity
      rcases (sub_nonneg.2 hab).lt_or_eq with hlt | heq
      · have hpos : 0 < zDist (segPt x y a) (segPt x y b) := by rw [hdist]; positivity
        have hcond : zDist (segPt x y a) (segPt x y b) ≤ (segPt x y a).1 / 2 := by
          rw [hdist]; nlinarith
        have hw := pairW _ _ h hpos hcond
        rw [hdist, Real.mul_rpow (by linarith) hd.le] at hw
        -- `(b-a)^α ≤ (b-a)^{1/2} = √(b-a)`
        have hl : (b - a) ^ α ≤ Real.sqrt (b - a) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_ge hlt (by linarith) hα.le
        have hpa : 0 < (segPt x y a).1 := by linarith
        -- `x.1^{1/2} ≤ √2 (segPt a).1^{1/2}`
        have hratio : x.1 ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (segPt x y a).1 ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
        calc x.1 ^ (1 / 2 : ℝ) * |f (segPt x y a) - f (segPt x y b)|
            ≤ Real.sqrt 2 * ((segPt x y a).1 ^ (1 / 2 : ℝ)
                * |f (segPt x y a) - f (segPt x y b)|) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
          _ ≤ Real.sqrt 2 * (m * ((b - a) ^ α * d ^ α)) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
          _ ≤ Real.sqrt 2 * (m * (Real.sqrt (b - a) * d ^ α)) := by gcongr
          _ = Real.sqrt 2 * m * Real.sqrt (b - a) * d ^ α := by ring
      · have hab' : a = b := by linarith
        subst hab'
        simp only [sub_self, abs_zero, mul_zero, Real.sqrt_zero, zero_mul, le_refl]
    have e1 := seg 0 τ₁ le_rfl a1 (by linarith) (hconv _ _ s1)
    have e2 := seg τ₁ τ₂ a1 a2 a3 (hconv _ _ s2)
    have e3 := seg τ₂ 1 (by linarith) a3 le_rfl (hconv _ _ s3)
    rw [segPt_zero] at e1; rw [segPt_one] at e3
    have hsum := sqrt_two_mul_sum_le (l₁ := τ₁ - 0) (l₂ := τ₂ - τ₁) (l₃ := 1 - τ₂)
      (by linarith) (by linarith) (by linarith) (by ring)
    have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
    calc x.1 ^ (1 / 2 : ℝ) * |f x - f y|
        ≤ x.1 ^ (1 / 2 : ℝ) * (|f x - f (segPt x y τ₁)| + |f (segPt x y τ₁) - f (segPt x y τ₂)|
          + |f (segPt x y τ₂) - f y|) := by
          apply mul_le_mul_of_nonneg_left _ hsx.le
          have := abs_sub_le (f x) (f (segPt x y τ₁)) (f y)
          have := abs_sub_le (f (segPt x y τ₁)) (f (segPt x y τ₂)) (f y)
          linarith
      _ ≤ m * d ^ α * (Real.sqrt 2 * (Real.sqrt (τ₁ - 0) + Real.sqrt (τ₂ - τ₁)
          + Real.sqrt (1 - τ₂))) := by nlinarith
      _ ≤ m * d ^ α * 3 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 * m * d ^ α := by ring
  calc zSemi α (Ω₁ ∪ Ω₂ ∪ Ω₃) f
      = holderSemi β (Ω₁ ∪ Ω₂ ∪ Ω₃) f + weightedSemi α (Ω₁ ∪ Ω₂ ∪ Ω₃) f := rfl
    _ ≤ ENNReal.ofReal (3 * m) + ENNReal.ofReal (3 * m) := add_le_add hH hW
    _ = 6 * M := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), show 3 * m + 3 * m = 6 * m by ring,
          ENNReal.ofReal_mul (by norm_num), hm, ENNReal.ofReal_toReal hMt, ENNReal.ofReal_ofNat]

/-! ### The node as written is false -/

lemma zSemi_subsingleton (α : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : Ω.Subsingleton) (f : ℝ × ℝ → ℝ) :
    zSemi α Ω f = 0 := by
  unfold zSemi holderSemi weightedSemi
  have h1 : (⨆ x ∈ Ω, ⨆ y ∈ Ω, ⨆ (_ : x ≠ y),
      ENNReal.ofReal (|f x - f y| / zDist x y ^ (α - 1 / 2))) = 0 := by
    refine le_antisymm (iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_) bot_le
    exact absurd (hΩ hx hy) hxy
  have h2 : (⨆ x ∈ Ω, ⨆ y ∈ Ω, ⨆ (_ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2),
      ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)) = 0 := by
    refine le_antisymm (iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_) bot_le
    exact absurd (hΩ hx hy) (ne_of_zDist_pos hxy.1)
  rw [h1, h2, add_zero]

/-- Graph node C3X-Z4 **as written is false**: with `Ω₁ = {(1,0)}`,
`Ω₂ = {(1,1)}`, `Ω₃ = ∅` (closed, convex, in `{ρ ≥ 0}`), `Δ = ℝ²` (convex) and `f(ρ,t) = t`,
every `⟨f⟩_{Ω_i}` is `0` while `⟨f⟩_Ω ≥ [f]_{β,Ω} ≥ 1`. The missing hypothesis is the convexity
of `Ω = ⋃ Ω_i` (see `c3xZ4_gluing_of_convex`). -/
theorem c3xZ4_counterexample (α : ℝ) :
    ∃ (Ω₁ Ω₂ Ω₃ Δ : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ IsClosed Ω₃ ∧ Convex ℝ Ω₁ ∧ Convex ℝ Ω₂ ∧ Convex ℝ Ω₃ ∧
      Ω₁ ∪ Ω₂ ∪ Ω₃ ⊆ Δ ∧ Convex ℝ Δ ∧ (∀ p ∈ Ω₁ ∪ Ω₂ ∪ Ω₃, 0 ≤ p.1) ∧
      ¬ (zSemi α (Ω₁ ∪ Ω₂ ∪ Ω₃) f
          ≤ 6 * max (zSemi α Ω₁ f) (max (zSemi α Ω₂ f) (zSemi α Ω₃ f))) := by
  refine ⟨{((1 : ℝ), (0 : ℝ))}, {((1 : ℝ), (1 : ℝ))}, ∅, univ, fun p => p.2,
    isClosed_singleton, isClosed_singleton, isClosed_empty, convex_singleton _,
    convex_singleton _, convex_empty, subset_univ _, convex_univ, ?_, ?_⟩
  · rintro p ((hp | hp) | hp)
    · rw [mem_singleton_iff.1 hp]; norm_num
    · rw [mem_singleton_iff.1 hp]; norm_num
    · exact absurd hp (notMem_empty p)
  rw [zSemi_subsingleton α subsingleton_singleton, zSemi_subsingleton α subsingleton_singleton,
    zSemi_subsingleton α subsingleton_empty]
  simp only [max_self, mul_zero, nonpos_iff_eq_zero]
  intro h
  have hpos : (1 : ℝ≥0∞) ≤ zSemi α ({((1 : ℝ), (0 : ℝ))} ∪ {((1 : ℝ), (1 : ℝ))} ∪ ∅)
      (fun p => p.2) := by
    refine le_trans ?_ le_self_add
    unfold holderSemi
    have hx : ((1 : ℝ), (0 : ℝ)) ∈ ({((1 : ℝ), (0 : ℝ))} ∪ {((1 : ℝ), (1 : ℝ))} ∪ ∅ : Set _) := by
      simp
    have hy : ((1 : ℝ), (1 : ℝ)) ∈ ({((1 : ℝ), (0 : ℝ))} ∪ {((1 : ℝ), (1 : ℝ))} ∪ ∅ : Set _) := by
      simp
    have hne : ((1 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (1 : ℝ)) := by simp
    have hd : zDist ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) = 1 := by simp [zDist]
    refine le_trans ?_ (le_iSup₂ (f := fun x _ => ⨆ y ∈ ({((1 : ℝ), (0 : ℝ))} ∪
      {((1 : ℝ), (1 : ℝ))} ∪ ∅ : Set (ℝ × ℝ)), ⨆ (_ : x ≠ y),
      ENNReal.ofReal (|(fun p : ℝ × ℝ => p.2) x - (fun p : ℝ × ℝ => p.2) y|
        / zDist x y ^ (α - 1 / 2))) _ hx)
    refine le_trans ?_ (le_iSup₂ (f := fun y _ => ⨆ (_ : ((1 : ℝ), (0 : ℝ)) ≠ y),
      ENNReal.ofReal (|(fun p : ℝ × ℝ => p.2) ((1 : ℝ), (0 : ℝ)) - (fun p : ℝ × ℝ => p.2) y|
        / zDist ((1 : ℝ), (0 : ℝ)) y ^ (α - 1 / 2))) _ hy)
    refine le_trans ?_ (le_iSup (f := fun (_ : ((1 : ℝ), (0 : ℝ)) ≠ ((1 : ℝ), (1 : ℝ))) =>
      ENNReal.ofReal (|(fun p : ℝ × ℝ => p.2) ((1 : ℝ), (0 : ℝ))
        - (fun p : ℝ × ℝ => p.2) ((1 : ℝ), (1 : ℝ))|
        / zDist ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) ^ (α - 1 / 2))) hne)
    rw [hd]; simp
  rw [h] at hpos
  exact absurd hpos (by simp)

end ZClass
end CriticalCollapse
