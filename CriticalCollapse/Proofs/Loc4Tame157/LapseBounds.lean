module

public import CriticalCollapse.Proofs.Loc4Tame157.SourceCalculus
public import CriticalCollapse.Proofs.Loc4Tame157.Regularity

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 SmallSet2.Unique _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME: the exponential summand in
the lapse source has the stated lower-order bound at every order. -/
theorem loc4Tame_expSourceBound {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) {n : ℕ}
    {Λ L : ℝ} {ω : ℝ × ℝ → ℝ} (hL : 1 ≤ L) (hΛ : |Λ| ≤ L)
    (hω : ContDiffOn ℝ n ω D) (hωL : ∀ i ≤ n, fieldOrderNorm i D ω ≤ L)
    (hexp : ∀ p ∈ D, Real.exp (ω p) ≤ 2) :
    fieldOrderNorm n D (fun p => 2 * |Λ| * Real.exp (ω p)) ≤
      4 * (n.bell : ℝ) * L ^ (n + 1) := by
  have he : fieldOrderNorm n D (fun p => Real.exp (ω p)) ≤ 2 * (n.bell : ℝ) * L ^ n :=
    orderNorm_le_of_mixed hu hcl hω.exp (by positivity)
      (fun a b hab => exp_mixed_uniform hc hu hL hω hexp hωL a b (by omega))
  have ha : |2 * (|Λ|)| ≤ 2 * L := by rw [abs_mul, abs_abs]; norm_num; linarith
  calc _ ≤ |2 * (|Λ|)| * fieldOrderNorm n D (fun p => Real.exp (ω p)) :=
          orderNorm_const_mul_le hc hu hω.exp _
    _ ≤ (2 * L) * (2 * (n.bell : ℝ) * L ^ n) :=
          mul_le_mul ha he (fieldOrderNorm_nonneg _ _ _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Graph node LOC4-TAME, Step 3: the lapse-source
bounds isolate the two endpoint top derivatives in each quadratic scalar term. -/
theorem loc4Tame_lapseBounds {Λ t₀ δ L T : ℝ} {m : ℕ} {X : Triple}
    (hδ : 0 < δ) (hm : 3 ≤ m) (hL : 1 ≤ L) (hT : 0 ≤ T) (hΛ : |Λ| ≤ L)
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (hωL : ∀ i ≤ m - 1, fieldOrderNorm i (deltaJ t₀ δ) X.2.1 ≤ L)
    (hφL : ∀ i ≤ m - 1, fieldOrderNorm i (deltaJ t₀ δ) X.2.2 ≤ L)
    (hφT : fieldOrderNorm m (deltaJ t₀ δ) X.2.2 ≤ T)
    (hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) ≤ 2) :
    fieldOrderNorm (m - 2) (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) ≤
      2 ^ (m - 1) * L ^ 2 + 4 * ((m - 2).bell : ℝ) * L ^ (m - 1) ∧
    fieldOrderNorm (m - 1) (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) ≤
      4 * L * T + 2 ^ m * L ^ 2 + 4 * ((m - 1).bell : ℝ) * L ^ m := by
  let D := deltaJ t₀ δ
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hL0 : 0 ≤ L := by linarith
  have hn : m - 1 + 1 = m := by omega
  have hn2 : m - 2 + 1 = m - 1 := by omega
  have hd : ∀ e, ContDiffOn ℝ (m - 1 : ℕ) (pd D e X.2.2) D := by
    intro e
    have hh : ContDiffOn ℝ (m - 1 + 1 : ℕ) X.2.2 D := by simpa only [hn] using hφ
    cases e <;> exact contDiffOn_dirD hu hh
  have hlo : ∀ e a b, a + b ≤ m - 2 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e X.2.2)) p| ≤ L := by
    intro e a b hab p hp
    exact (mixed_pd_le_orderNorm hc hu (hφ.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp).trans
      (hφL _ (by omega))
  have htop : ∀ e a b, a + b = m - 1 → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] (pd D e X.2.2)) p| ≤ T := by
    intro e a b hab p hp
    have he : a + b + 1 = m := by omega
    have hh := mixed_pd_le_orderNorm hc hu (hφ.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ m))) e hp
    simpa only [he] using hh.trans (by simpa only [he] using hφT)
  have hslo : ∀ e, fieldOrderNorm (m - 2) D (fun p => pd D e X.2.2 p ^ 2) ≤
      2 ^ (m - 2) * L * L := by
    intro e
    simpa only [pow_two] using orderNorm_mul_uniform hu hcl
      ((hd e).of_le (by exact_mod_cast (by omega : m - 2 ≤ m - 1)))
      ((hd e).of_le (by exact_mod_cast (by omega : m - 2 ≤ m - 1))) hL0 hL0 (hlo e) (hlo e)
  have hshi : ∀ e, fieldOrderNorm (m - 1) D (fun p => pd D e X.2.2 p ^ 2) ≤
      2 * L * T + 2 ^ (m - 1) * L ^ 2 := by
    intro e
    simpa only [pow_two] using orderNorm_mul_top_both hu hcl (by omega : 1 ≤ m - 1)
      (hd e) (hd e) hL0 hT (fun a b hab => hlo e a b (by omega))
      (fun a b hab => hlo e a b (by omega)) (htop e) (htop e)
  have hs : ∀ n ≤ m - 1, fieldOrderNorm n D (lapseSource Λ t₀ δ X) ≤
      fieldOrderNorm n D (fun p => pd D false X.2.2 p ^ 2) +
      fieldOrderNorm n D (fun p => pd D true X.2.2 p ^ 2) +
      4 * (n.bell : ℝ) * L ^ (n + 1) := by
    intro n hnm
    have hV : ContDiffOn ℝ n (fun p => pd D false X.2.2 p ^ 2) D := ((hd false).of_le (by exact_mod_cast hnm)).pow 2
    have hU : ContDiffOn ℝ n (fun p => pd D true X.2.2 p ^ 2) D := ((hd true).of_le (by exact_mod_cast hnm)).pow 2
    have hE : ContDiffOn ℝ n (fun p => 2 * |Λ| * Real.exp (X.2.1 p)) D :=
      contDiffOn_const.mul (hω.of_le (by exact_mod_cast (by omega : n ≤ m))).exp
    exact (orderNorm_add_le hc hu (hV.sub hU) hE).trans
      (add_le_add (orderNorm_sub_le hc hu hV hU)
        (loc4Tame_expSourceBound hc hu hcl hL hΛ (hω.of_le (by exact_mod_cast (by omega : n ≤ m)))
          (fun i hi => hωL i (by omega)) hexp))
  have h2lo : (2 : ℝ) ^ (m - 1) = 2 ^ (m - 2) * 2 := by
    rw [← hn2, pow_succ]
  have h2hi : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← hn]
    rw [pow_succ]
  constructor
  · calc _ ≤ 2 * (2 ^ (m - 2) * L * L) + 4 * ((m - 2).bell : ℝ) * L ^ (m - 2 + 1) := by
          linarith [hs (m - 2) (by omega), hslo false, hslo true]
      _ = _ := by rw [hn2, h2lo]; ring
  · calc _ ≤ 2 * (2 * L * T + 2 ^ (m - 1) * L ^ 2) + 4 * ((m - 1).bell : ℝ) * L ^ (m - 1 + 1) := by
          linarith [hs (m - 1) le_rfl, hshi false, hshi true]
      _ = _ := by rw [hn, h2hi]; ring

end CriticalCollapse.Loc4Tame157
