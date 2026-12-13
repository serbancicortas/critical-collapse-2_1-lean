module

public import CriticalCollapse.Proofs.Loc4Tame157.SourceCalculus
public import CriticalCollapse.Proofs.Loc4Tame157.Regularity
public import CriticalCollapse.Proofs.GtCt14d.SourceJets

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 SmallSet2.Unique _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME, Step 4: the null quadratic
form in first derivatives has two top-order endpoints in each product. -/
theorem loc4Tame_nullFormBounds {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) {m : ℕ} (hm : 3 ≤ m)
    {f g : ℝ × ℝ → ℝ} {L T : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hf : ContDiffOn ℝ m f D) (hg : ContDiffOn ℝ m g D)
    (hfL : ∀ i ≤ m - 1, fieldOrderNorm i D f ≤ L)
    (hgL : ∀ i ≤ m - 1, fieldOrderNorm i D g ≤ L)
    (hfT : fieldOrderNorm m D f ≤ T) (hgT : fieldOrderNorm m D g ≤ T) :
    ContDiffOn ℝ (m - 1 : ℕ)
      (fun p => pd D false f p * pd D false g p - pd D true f p * pd D true g p) D ∧
    (∀ j ≤ m - 2, fieldOrderNorm j D
      (fun p => pd D false f p * pd D false g p - pd D true f p * pd D true g p) ≤
        2 ^ (m - 1) * L ^ 2) ∧
    fieldOrderNorm (m - 1) D
      (fun p => pd D false f p * pd D false g p - pd D true f p * pd D true g p) ≤
        4 * L * T + 2 ^ m * L ^ 2 := by
  have hL0 : 0 ≤ L := by linarith
  have hn : m - 1 + 1 = m := by omega
  have hd : ∀ e, ContDiffOn ℝ (m - 1 : ℕ) (pd D e f) D ∧
      ContDiffOn ℝ (m - 1 : ℕ) (pd D e g) D := by
    intro e
    have hfn : ContDiffOn ℝ (m - 1 + 1 : ℕ) f D := by simpa only [hn] using hf
    have hgn : ContDiffOn ℝ (m - 1 + 1 : ℕ) g D := by simpa only [hn] using hg
    cases e <;> exact ⟨contDiffOn_dirD hu hfn, contDiffOn_dirD hu hgn⟩
  have hlof : ∀ e a b, a + b ≤ m - 2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e f)) p| ≤ L := by
    intro e a b hab p hp
    exact (mixed_pd_le_orderNorm hc hu (hf.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp).trans
      (hfL _ (by omega))
  have hlog : ∀ e a b, a + b ≤ m - 2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e g)) p| ≤ L := by
    intro e a b hab p hp
    exact (mixed_pd_le_orderNorm hc hu (hg.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp).trans
      (hgL _ (by omega))
  have htopf : ∀ e a b, a + b = m - 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e f)) p| ≤ T := by
    intro e a b hab p hp
    have he : a + b + 1 = m := by omega
    have hh := mixed_pd_le_orderNorm hc hu (hf.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp
    simpa only [he] using hh.trans (by simpa only [he] using hfT)
  have htopg : ∀ e a b, a + b = m - 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e g)) p| ≤ T := by
    intro e a b hab p hp
    have he : a + b + 1 = m := by omega
    have hh := mixed_pd_le_orderNorm hc hu (hg.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp
    simpa only [he] using hh.trans (by simpa only [he] using hgT)
  have cp : ∀ e, ContDiffOn ℝ (m - 1 : ℕ) (fun p => pd D e f p * pd D e g p) D :=
    fun e => (hd e).1.mul (hd e).2
  refine ⟨(cp false).sub (cp true), ?_, ?_⟩
  · intro j hj
    have hb : ∀ e, fieldOrderNorm j D (fun p => pd D e f p * pd D e g p) ≤ 2 ^ j * L * L := by
      intro e
      exact orderNorm_mul_uniform hu hcl ((hd e).1.of_le (by exact_mod_cast (by omega : j ≤ m - 1)))
        ((hd e).2.of_le (by exact_mod_cast (by omega : j ≤ m - 1))) hL0 hL0
        (fun a b hab => hlof e a b (by omega)) (fun a b hab => hlog e a b (by omega))
    have hh := orderNorm_sub_le hc hu ((cp false).of_le (by exact_mod_cast (by omega : j ≤ m - 1)))
      ((cp true).of_le (by exact_mod_cast (by omega : j ≤ m - 1)))
    have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 2 * (2 ^ j * L * L) := by linarith [hb false, hb true]
      _ = 2 ^ (j + 1) * L ^ 2 := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg L)
  · have hb : ∀ e, fieldOrderNorm (m - 1) D (fun p => pd D e f p * pd D e g p) ≤
        2 * L * T + 2 ^ (m - 1) * L ^ 2 := by
      intro e
      exact orderNorm_mul_top_both hu hcl (by omega : 1 ≤ m - 1) (hd e).1 (hd e).2 hL0 hT
        (fun a b hab => hlof e a b (by omega)) (fun a b hab => hlog e a b (by omega)) (htopf e) (htopg e)
    have hh := orderNorm_sub_le hc hu (cp false) (cp true)
    have hp : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [← hn]
      rw [pow_succ]
    rw [hp]
    linarith [hb false, hb true]

/-- Graph node LOC4-TAME, Step 4: the scalar-source
bounds use reciprocal derivatives only through order m-1, hence only lower
orders of R. The only top terms come from the numerator W. -/
theorem loc4Tame_scalarBounds {t₀ δ L T : ℝ} {m : ℕ} {X : Triple}
    (hδ : 0 < δ) (hm : 3 ≤ m) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hR : ContDiffOn ℝ m (loc4R t₀ δ X.1) (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (hRL : ∀ i ≤ m - 1, fieldOrderNorm i (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤ L)
    (hφL : ∀ i ≤ m - 1, fieldOrderNorm i (deltaJ t₀ δ) X.2.2 ≤ L)
    (hRT : fieldOrderNorm m (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤ T)
    (hφT : fieldOrderNorm m (deltaJ t₀ δ) X.2.2 ≤ T)
    (hRhalf : ∀ p ∈ deltaJ t₀ δ, 1 / 2 ≤ loc4R t₀ δ X.1 p) :
    fieldOrderNorm (m - 2) (deltaJ t₀ δ) (scalarSource t₀ δ X) ≤
      2 ^ (3 * m - 4) * (fubini (m - 2) : ℝ) * L ^ m ∧
    fieldOrderNorm (m - 1) (deltaJ t₀ δ) (scalarSource t₀ δ X) ≤
      8 * L * T + 2 ^ (m + 1) * L ^ 2 +
        2 ^ (3 * m - 2) * (fubini (m - 1) : ℝ) * L ^ (m + 1) := by
  let D := deltaJ t₀ δ
  let Q : ℝ × ℝ → ℝ := fun p => (loc4R t₀ δ X.1 p)⁻¹
  let W := scalarNumerator t₀ δ X
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hRpos : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := by intro p hp; linarith [hRhalf p hp]
  have cQ : ContDiffOn ℝ (m - 1 : ℕ) Q D :=
    (hR.of_le (by exact_mod_cast Nat.sub_le m 1)).inv (fun p hp => (hRpos p hp).ne')
  have hW := loc4Tame_nullFormBounds hc hu hcl hm hL hT hR hφ hRL hφL hRT hφT
  have cW : ContDiffOn ℝ (m - 1 : ℕ) W D := hW.1
  have wlow : ∀ a b, a + b ≤ m - 2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] W) p| ≤ 2 ^ (m - 1) * L ^ 2 := by
    intro a b hab p hp
    exact (mixed_le_orderNorm hc hu (cW.of_le (by exact_mod_cast (by omega : a + b ≤ m - 1))) hp).trans
      (hW.2.1 _ hab)
  have hWT : fieldOrderNorm (m - 1) D W ≤ 4 * L * T + 2 ^ m * L ^ 2 := hW.2.2
  have wtop : ∀ a b, a + b = m - 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] W) p| ≤ 4 * L * T + 2 ^ m * L ^ 2 := by
    intro a b hab p hp
    have hh := mixed_le_orderNorm hc hu (cW.of_le (by exact_mod_cast (by omega : a + b ≤ m - 1))) hp
    simpa only [hab] using hh.trans (by simpa only [hab] using hWT)
  have qlow := inv_mixed_uniform hc hu (by omega : 1 ≤ m - 2) hL
    (hR.of_le (by exact_mod_cast (by omega : m - 2 ≤ m))) hRhalf (fun i hi => hRL i (by omega))
  have qall := inv_mixed_uniform hc hu (by omega : 1 ≤ m - 1) hL
    (hR.of_le (by exact_mod_cast Nat.sub_le m 1)) hRhalf hRL
  rw [show m - 2 + 1 = m - 1 by omega] at qlow
  rw [show m - 1 + 1 = m by omega] at qall
  have qzero : ∀ p ∈ D, |Q p| ≤ 2 := by
    intro p hp
    dsimp [Q]
    rw [abs_of_pos (inv_pos.mpr (hRpos p hp))]
    have hh := (inv_le_comm₀ (hRpos p hp) (by norm_num : (0 : ℝ) < 2)).2
    exact hh (by linarith [hRhalf p hp])
  have heq : scalarSource t₀ δ X = fun p => W p * Q p := by
    funext p
    dsimp [scalarSource, W, Q, scalarNumerator]
    ring
  rw [heq]
  constructor
  · have hprod := orderNorm_mul_uniform hu hcl
      (cQ.of_le (by exact_mod_cast (by omega : m - 2 ≤ m - 1)))
      (cW.of_le (by exact_mod_cast (by omega : m - 2 ≤ m - 1)))
      (A := 2 ^ (m - 1) * (fubini (m - 2) : ℝ) * L ^ (m - 2))
      (B := 2 ^ (m - 1) * L ^ 2) (by positivity) (by positivity) qlow wlow
    have he : (fun p => W p * Q p) = fun p => Q p * W p := by funext p; ring
    rw [he]
    refine hprod.trans_eq ?_
    have h2 : (2 : ℝ) ^ (3 * m - 4) = 2 ^ (m - 2) * 2 ^ (m - 1) * 2 ^ (m - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp : L ^ m = L ^ (m - 2) * L ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [h2, hp]
    ring
  · have hprod := orderNorm_mul_top_left hu hcl cW cQ
      (A := 2 ^ (m - 1) * L ^ 2)
      (B := 2 ^ m * (fubini (m - 1) : ℝ) * L ^ (m - 1))
      (U := 4 * L * T + 2 ^ m * L ^ 2) (V := 2)
      (by positivity) (by positivity) (by positivity) (by norm_num)
      (fun a b hab => wlow a b (by omega)) wtop qall qzero
    refine hprod.trans_eq ?_
    have h2 : (2 : ℝ) ^ (3 * m - 2) = 2 ^ (m - 1) * 2 ^ (m - 1) * 2 ^ m := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hp : L ^ (m + 1) = L ^ 2 * L ^ (m - 1) := by rw [← pow_add]; congr 1; omega
    rw [h2, hp, pow_succ]
    ring

end CriticalCollapse.Loc4Tame157
