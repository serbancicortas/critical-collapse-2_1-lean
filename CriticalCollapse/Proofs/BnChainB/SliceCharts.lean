module

public import CriticalCollapse.Proofs.BnChainB.Chart
public import CriticalCollapse.Proofs.BnChainB.IntegralJets

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-CH, transfer on arbitrary closed source pieces
(BNCD-CLOSE §3.5). Each contained outgoing slice may have its own
interval, as in Region I and the first strip. Neither source nor target
piece is required to be a rectangle. The conclusion uses the frozen
partialV on the ORIGINAL piece, including one-sided endpoints. The
logarithmic lapse includes the complete chart Jacobian. -/
theorem bncdCH_on_slices (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (D Dsrc : Set (ℝ × ℝ)) (s t : Set ℝ) (u : ℝ)
      (x : ℝ → ℝ) (f ell F L : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → UniqueDiffOn ℝ Dsrc →
      UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      ContDiffOn ℝ 3 F D → ContDiffOn ℝ 3 L D →
      ContDiffOn ℝ 3 f Dsrc → ContDiffOn ℝ 3 ell Dsrc →
      (∀ z ∈ s, (u,z) ∈ D) → (∀ y ∈ t, (u,y) ∈ Dsrc) →
      ContDiffOn ℝ 4 x s → MapsTo x s t →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ s,
        |iteratedDerivWithin j x s z| ≤ K) →
      (∀ z ∈ s, K⁻¹ ≤ derivWithin x s z) →
      (∀ z ∈ s, F (u,z) = f (u,x z) ∧
        L (u,z) = ell (u,x z)+Real.log (derivWithin x s z)) →
      (∀ j : ℕ, j ≤ 3 → ∀ y ∈ t,
        |((partialV Dsrc)^[j] f) (u,y)| ≤ M ∧
        |((partialV Dsrc)^[j] ell) (u,y)| ≤ M) →
      ∀ j : ℕ, j ≤ 3 → ∀ z ∈ s,
        |((partialV D)^[j] F) (u,z)| ≤ C ∧
        |((partialV D)^[j] L) (u,z)| ≤ C := by
  obtain ⟨C,hC,htransfer⟩ := bncdCH_scalar_lapse K M hK hM
  refine ⟨C,hC,?_⟩
  intro D Dsrc s t u x f ell F L hD hDs hs ht hF hL hf hell hline hlineSrc
    hx hmap hxB hlo heq hsource
  have hfSlice : ContDiffOn ℝ 3 (fun y => f (u,y)) t :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hlineSrc
  have hellSlice : ContDiffOn ℝ 3 (fun y => ell (u,y)) t :=
    hell.comp (contDiffOn_const.prodMk contDiffOn_id) hlineSrc
  have hsourceSlice : ∀ j : ℕ, j ≤ 3 → ∀ y ∈ t,
      |iteratedDerivWithin j (fun z => f (u,z)) t y| ≤ M ∧
      |iteratedDerivWithin j (fun z => ell (u,z)) t y| ≤ M := by
    intro j hj y hy
    rw [bncdTU_slice_jet hDs ht u hlineSrc j (hf.of_le (by exact_mod_cast hj)) y hy,
      bncdTU_slice_jet hDs ht u hlineSrc j (hell.of_le (by exact_mod_cast hj)) y hy]
    exact hsource j hj y hy
  have hb := (htransfer s t hs ht x (fun y => f (u,y)) (fun y => ell (u,y))
    hx hfSlice hellSlice hmap hxB hlo hsourceSlice).2.2
  intro j hj z hz
  rw [← bncdTU_slice_jet hD hs u hline j (hF.of_le (by exact_mod_cast hj)) z hz,
    ← bncdTU_slice_jet hD hs u hline j (hL.of_le (by exact_mod_cast hj)) z hz,
    iteratedDerivWithin_congr (fun y hy => (heq y hy).1) hz,
    iteratedDerivWithin_congr (fun y hy => (heq y hy).2) hz]
  exact hb j hj z hz

end CriticalCollapse.BnChainB
