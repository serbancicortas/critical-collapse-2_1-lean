module

public import CriticalCollapse.Proofs.Gt22Fp166.ScalarRectangle
public import CriticalCollapse.Proofs.Gt22Fp166.WordSwap

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740):
the outgoing pure scalar estimate follows by exchanging the null coordinates;
it has the same coefficient and exact lower-jet hypotheses as the incoming estimate. -/
theorem gt22_scalarPure_rectangle_v (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hn : 1 ≤ n) :
    ∃ M ≥ 0, ∀ (k : ℕ) (Λ u₀ u₁ v₀ v₁ : ℝ), u₀ < u₁ → v₀ < v₁ →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution k Λ Q Ω r φ → n+1 ≤ k →
      (∀ p ∈ Q, r₀ ≤ r p) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ Q, |wordPartial Q w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
        ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      ∀ A ≥ 0, (∀ v ∈ Icc v₀ v₁, |((partialV Q)^[n+1] φ) (u₀,v)| ≤ A) →
      ∀ p ∈ Q, |((partialV Q)^[n+1] φ) p| ≤
        (A+(u₁-u₀)*M)*Real.exp (M*(u₁-u₀)) := by
  obtain ⟨M,hM,hrect⟩ := gt22_scalarPure_rectangle n r₀ C hr₀ hC hn
  refine ⟨M,hM,?_⟩
  intro k Λ u₀ u₁ v₀ v₁ hu hv Ω r φ Q hs hnk hr br bp bm A hA hedge p hp
  let T := Prod.swap ⁻¹' Q
  have hTeq : T = Icc v₀ v₁ ×ˢ Icc u₀ u₁ := by ext p; exact and_comm
  have hQ : UniqueDiffOn ℝ Q := hs.2.1
  have hT : UniqueDiffOn ℝ T := by
    rw [hTeq]
    exact (uniqueDiffOn_Icc hv).prod (uniqueDiffOn_Icc hu)
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ Q := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cr : ContDiffOn ℝ (n+1 : ℕ) r Q := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hsw : IsDoubleNullSolution k Λ T
      (fun q => Ω q.swap) (fun q => r q.swap) (fun q => φ q.swap) := by
    rw [hTeq]
    simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using
      gt10_swap_solution hu.ne hv.ne
        (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hs)
  have sw {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ (n+1 : ℕ) f Q)
      (w : List Bool) (hw : w.length ≤ n+1) :
      ∀ q ∈ T, wordPartial T w (fun x => f x.swap) q =
        wordPartial Q (w.map Bool.not) f q.swap :=
    gt22_word_swap hQ hT w (cf.of_le (by exact_mod_cast hw))
  have counts (w : List Bool) :
      (w.map Bool.not).count true=w.count false ∧
      (w.map Bool.not).count false=w.count true := by
    constructor
    · simpa using List.count_map_of_injective w Bool.not Bool.not_injective false
    · simpa using List.count_map_of_injective w Bool.not Bool.not_injective true
  have bR : ∀ w : List Bool, w.length ≤ n+1 → ∀ q ∈ T,
      |wordPartial T w (fun x => r x.swap) q| ≤ C := by
    intro w hw q hq
    rw [sw cr w hw q hq]
    exact br _ (by simpa using hw) q.swap hq
  have bP : ∀ w : List Bool, w.length ≤ n → ∀ q ∈ T,
      |wordPartial T w (fun x => φ x.swap) q| ≤ C := by
    intro w hw q hq
    rw [sw cp w (by omega) q hq]
    exact bp _ (by simpa using hw) q.swap hq
  have bM : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
      ∀ q ∈ T, |wordPartial T w (fun x => φ x.swap) q| ≤ C := by
    intro w hw hwu hwv q hq
    rw [sw cp w hw q hq]
    exact bm _ (by simpa using hw) (by rw [(counts w).1]; exact hwv)
      (by rw [(counts w).2]; exact hwu) q.swap hq
  have bE : ∀ v ∈ Icc v₀ v₁,
      |((partialU T)^[n+1] (fun x => φ x.swap)) (v,u₀)| ≤ A := by
    intro v hv'
    rw [gt22_pure_swap hQ hT (n+1) cp (show (v,u₀) ∈ T from ⟨⟨le_rfl,hu.le⟩,hv'⟩)]
    exact hedge v hv'
  have hh := hrect k Λ v₀ v₁ u₀ u₁ hv hu
    (fun q => Ω q.swap) (fun q => r q.swap) (fun q => φ q.swap)
  rw [← hTeq] at hh
  have hh' := hh hsw hnk (fun q hq => hr q.swap hq) bR bP bM A hA bE p.swap
    (show p.swap ∈ T from hp)
  rw [gt22_pure_swap hQ hT (n+1) cp (show p.swap ∈ T from hp)] at hh'
  exact hh'

end CriticalCollapse.Gt22Fp166
