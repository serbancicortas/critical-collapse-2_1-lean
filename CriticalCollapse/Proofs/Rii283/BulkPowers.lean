module

public import CriticalCollapse.Proofs.Rii283.BulkModel

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the three exponent identities relating the two source coordinate charts. -/
lemma model_exponents {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    (2 - alphaC c) * (n : ℝ) = (c ^ 2 + 2) / 2 ∧
    (2 - alphaC c) * (2 * (n : ℝ) - 1) = alphaC c + c ^ 2 ∧
    alphaC c / (2 * c ^ 2) = (c ^ 2 + 1) / 2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 2 * (n : ℝ) ≠ 0 := by linarith
  have hrel := (eq_div_iff hn0).1 hc
  have hq0 := (Eiib299.csq_bounds_of_eq hn hc).2.2.1
  have hmul := congrArg (fun x : ℝ => x * (c ^ 2 + 2)) hrel
  have hfirst : (2 - alphaC c) * (n : ℝ) = (c ^ 2 + 2) / 2 := by
    dsimp [alphaC]
    nlinarith only [hmul, hrel]
  refine ⟨hfirst, ?_, ?_⟩
  · have hm := congrArg (fun x : ℝ => x * (2 - alphaC c)) hrel
    have hf := congrArg (fun x : ℝ => x * (2 * c ^ 2)) hfirst
    dsimp [alphaC] at hm hf ⊢
    nlinarith only [hm, hf]
  · have hc0 : c ≠ 0 := by intro hz; simp [hz] at hq0
    unfold alphaC
    field_simp [hc0]

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the approximate-approximate product model integral has exponent alpha/(2c²). -/
lemma model_approx_product {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V,
      |t| ^ (-(3 / 2 : ℝ)) * |W| ^ ((n : ℝ) - 1)) ≤
      (K ^ (n : ℝ) / ((n : ℝ) * ((c ^ 2 + 1) / 2))) * |u| ^ (alphaC c / (2 * c ^ 2)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, _, h3⟩ := model_exponents hn hc
  have he : -(3 / 2 : ℝ) + (2 - alphaC c) * ((n : ℝ) - 1 + 1) + 1 =
      (c ^ 2 + 1) / 2 := by rw [sub_add_cancel]; linarith only [h1]
  have H := model_integral_bound hn hc hΛ hp hnd hK hVC
    (a := -(3 / 2 : ℝ)) (b := (n : ℝ) - 1) (by linarith)
    (by nlinarith [sq_nonneg c] : -1 < -(3 / 2 : ℝ) + (2 - alphaC c) * ((n : ℝ) - 1 + 1))
  simp only [sub_add_cancel] at H
  have he' : -(3 / 2 : ℝ) + (2 - alphaC c) * (n : ℝ) + 1 = (c ^ 2 + 1) / 2 := by
    linarith only [h1]
  rw [he'] at H
  rw [h3]
  exact H

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the incoming approximate factor paired with A1 has model exponent 2-alpha. -/
lemma model_incoming_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ _W in coordV n (vCurve c Λ t)..V,
      |t| ^ (-(1 : ℝ))) ≤ (K / (2 - alphaC c)) * |u| ^ (2 - alphaC c) := by
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have H := model_integral_bound hn hc hΛ hp hnd hK hVC
    (a := -1) (b := 0) (by norm_num) (by linarith)
  simpa using H

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the outgoing approximate factor paired with A2 has model exponent alpha. -/
lemma model_outgoing_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V,
      |t| ^ (-1 - c ^ 2) * |W| ^ (2 * (n : ℝ) - 2)) ≤
      (K ^ (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * alphaC c)) * |u| ^ (alphaC c) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < alphaC c := by
    unfold alphaC
    exact mul_pos (Eiib299.csq_bounds_of_eq hn hc).2.2.1 (by positivity)
  have he : -1 - c ^ 2 + (2 - alphaC c) * (2 * (n : ℝ) - 2 + 1) + 1 = alphaC c := by
    rw [show 2 * (n : ℝ) - 2 + 1 = 2 * (n : ℝ) - 1 by ring,
      (model_exponents hn hc).2.1]
    ring
  have H := model_integral_bound hn hc hΛ hp hnd hK hVC
    (a := -1 - c ^ 2) (b := 2 * (n : ℝ) - 2) (by linarith) (by linarith)
  simp only [show 2 * (n : ℝ) - 2 + 1 = 2 * (n : ℝ) - 1 by ring] at H
  have he' : -1 - c ^ 2 + (2 - alphaC c) * (2 * (n : ℝ) - 1) + 1 = alphaC c := by
    rw [(model_exponents hn hc).2.1]
    ring
  rw [he'] at H
  exact H

end CriticalCollapse.Rii283.Bulk
