module

public import CriticalCollapse.Proofs.RiEps.BondiHigherNull

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU (RIEOPEN-CLOSE §3.9;
 §4): simultaneous exact conversion of every
ordered radial/null Bondi derivative through order three. On the source
domain the radial operator is p^-1 partialV, with its varying denominator
differentiated at each iteration. Finite regularity of the actual image
jets is proved; no chart derivative identity is an input. -/
theorem bondiFrame_ordered_pullback
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ 3 f D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let F := fun q => f (inv q)
    let bar := fun q => -2*partialU D r (inv q)
    let N := fun g q => BondiConv2.bondiN B (bar q) g q
    let R := fun g q => partialV D g q/partialV D r q
    ∀ a b : ℕ, a+b ≤ 3 →
      ContDiffOn ℝ (3-(a+b) : ℕ) ((partialV B)^[a] (N^[b] F)) B ∧
      EqOn (fun p => ((partialV B)^[a] (N^[b] F)) (chart p))
        (R^[a] ((partialU D)^[b] f)) D := by
  intro chart B inv F bar N R
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hP p hp).ne')
  have H := bondi_iterateN_on_compactImage hD hcompact hsections hr hf hP
  have hreg (a b k : ℕ) (hab : k+a+b ≤ 3) :
      ContDiffOn ℝ k ((partialV B)^[a] (N^[b] F)) B := by
    have hNb := (H b (by omega)).1
    exact Calc.contDiffOn_iterate_partialV hB a k
      (hNb.of_le (by exact_mod_cast (by omega : k+a ≤ 3-b)))
  have hEq (a : ℕ) : ∀ b : ℕ, a+b ≤ 3 →
      EqOn (fun p => ((partialV B)^[a] (N^[b] F)) (chart p))
        (R^[a] ((partialU D)^[b] f)) D := by
    induction a with
    | zero =>
      intro b hb
      exact (H b (by omega)).2
    | succ a ih =>
      intro b hab p hp
      have hG := hreg a b 1 (by omega)
      have heq := ih b (by omega)
      have he := (Gt36.gt36_conversion_identities hD hp
        (hr.differentiableOn (by norm_num) p hp)
        (hG.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp))
        (hP p hp).ne').1
      rw [partialV_congr heq hp] at he
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact he
  intro a b hab
  exact ⟨hreg a b (3-(a+b)) (by omega),hEq a b hab⟩

end CriticalCollapse.RiEps
