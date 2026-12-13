module

public import CriticalCollapse.Proofs.GGGou2.Radius
public import CriticalCollapse.Proofs.GGGou2.IntegralCarrier
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.GGGou2.Projection

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- The scalar/componentwise conclusions (b)-(c) of GG-GOU, GTCONT-GAPS
L.90-93: all mixed derivative words and both pure-derivative Volterra identities.
The operators are exactly the frozen within-domain `partialU` and `partialV`. -/
structure GoursatIdentities (u₀ u₁ v₀ v₁ : ℝ) (k : ℕ) (f H : ℝ × ℝ → ℝ) : Prop where
  mixed : ∀ w : List Bool, 0 < w.count true → 0 < w.count false → w.length ≤ k →
    EqOn (wordPartial (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) w f)
      ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[w.count true - 1]
        ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[w.count false - 1] H))
      (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
  volterraU : ∀ n : ℕ, n + 1 ≤ k → ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
    ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
      iteratedDerivWithin (n + 1) (fun u => f (u, v₀)) (uIcc u₀ u₁) p.1 +
        ∫ t in v₀..p.2, ((partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (p.1, t)
  volterraV : ∀ n : ℕ, n + 1 ≤ k → ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
    ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n + 1] f) p =
      iteratedDerivWithin (n + 1) (fun v => f (u₀, v)) (uIcc v₀ v₁) p.2 +
        ∫ s in u₀..p.1, ((partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))^[n] H) (s, p.2)

/-- Graph node GG-GOU (GTCONT-GAPS Steps A-B, L.111-113): package the formal
and Volterra identities at every admissible order from regularity and the two
actual mixed equations. The top-order transverse derivatives are proved in
`pureU_mixed_derivative` and `pureV_mixed_derivative`. -/
theorem goursatIdentities_of_forcing {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    {k : ℕ} (hk : 2 ≤ k) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ (k - 1 : ℕ) H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hvu : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun t => partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f (p.1, t))
        (H p) (uIcc v₀ v₁) p.2)
    (huv : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasDerivWithinAt (fun s => partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f (s, p.2))
        (H p) (uIcc u₀ u₁) p.1) : GoursatIdentities u₀ u₁ v₀ v₁ k f H := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hconv : Convex ℝ Q := (convex_uIcc _ _).prod (convex_uIcc _ _)
  have hint := rectangle_interior_nonempty hu hv
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex hconv hint
  have hclosure : Q ⊆ closure (interior Q) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have hV : ContDiffOn ℝ 1 (partialV Q f) Q :=
    Calc.contDiffOn_partialV hQ (hf.of_le (by exact_mod_cast hk))
  have hbase : EqOn (partialU Q (partialV Q f)) H Q := by
    intro p hp
    exact (uniqueDiffOn_uIcc_of_ne hu p.1 hp.1).eq_deriv _
      (Calc.hasDerivWithinAt_slice_partialU hp.2 (hV.differentiableOn one_ne_zero p hp)) (huv p hp)
  refine ⟨?_, ?_, ?_⟩
  · exact fun w hwu hwv hw => formal_word_relation hQ hclosure hf hbase w hwu hwv hw
  · intro n hn
    exact volterraU_identity hu hv n (hf.of_le (by exact_mod_cast hn))
      (hH.of_le (by norm_cast; omega)) hvu
  · intro n hn
    exact volterraV_identity hu hv n (hf.of_le (by exact_mod_cast hn))
      (hH.of_le (by norm_cast; omega)) huv

/-- Graph node GG-GOU in full (GTCONT-GAPS L.79-95, proof L.100-174).
For all `k ≥ 2`, all real `Λ`, all nondegenerate closed characteristic rectangles
of any size and quadrant, a positive-radius `C¹` solution of (H2), with exactly
(H3)'s edge orders, is `C^k`, its radius is `C^(k+1)`, and it satisfies every formal
mixed relation in any order and both pure Volterra identities. The vector identities
are expressed under every continuous linear projection, in particular each of the
three coordinate projections; the radius identities hold one order higher.
No constraint, smallness, or additional solution-regularity premise is used. -/
theorem ggGou_full {Λ u₀ u₁ v₀ v₁ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀, v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (X (u, v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (X (u₀, v)).1) (uIcc v₀ v₁)) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    let F := fun p => waveF Λ (X p) (vectorU Q X p) (vectorV Q X p)
    ContDiffOn ℝ k X Q ∧
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => (X p).1) Q ∧
    ContDiffOn ℝ k (fun p => Real.exp (X p).2.1) Q ∧
    (∀ p ∈ Q, 0 < Real.exp (X p).2.1) ∧
    (∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      GoursatIdentities u₀ u₁ v₀ v₁ k (fun p => L (X p)) (fun p => L (F p))) ∧
    GoursatIdentities u₀ u₁ v₀ v₁ (k + 1) (fun p => (X p).1)
      (fun p => Λ / 2 * Real.exp (X p).2.1 * (X p).1) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let A := vectorU Q X
  let B := vectorV Q X
  let F := fun p => waveF Λ (X p) (A p) (B p)
  have hwave : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B := isC1WaveSolution_of_integral hu hv hsol hr
  obtain ⟨hX, hrC⟩ := ggGou_regularity hu hv hwave hr k hk hXB hXL hrB hrL
  have hF : ContDiffOn ℝ (k - 1 : ℕ) F Q :=
    waveForcing_regular hu hv hwave hr (k - 1) (hX.of_le (by norm_cast; omega))
  have hproj : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      GoursatIdentities u₀ u₁ v₀ v₁ k (fun p => L (X p)) (fun p => L (F p)) := by
    intro L
    obtain ⟨hvu, huv⟩ := projected_mixed_derivatives hu hv hwave hr L
    exact goursatIdentities_of_forcing hu hv hk (L.contDiff.comp_contDiffOn hX)
      (L.contDiff.comp_contDiffOn hF) hvu huv
  let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  obtain ⟨hvu, huv⟩ := projected_mixed_derivatives hu hv hwave hr Lr
  have hFr : ContDiffOn ℝ k (fun p => Λ / 2 * Real.exp (X p).2.1 * (X p).1) Q :=
    (contDiffOn_const.mul hX.snd.fst.exp).mul hX.fst
  have hrid : GoursatIdentities u₀ u₁ v₀ v₁ (k + 1) (fun p => (X p).1)
      (fun p => Λ / 2 * Real.exp (X p).2.1 * (X p).1) :=
    goursatIdentities_of_forcing hu hv (by omega) hrC
      (by simpa only [Nat.add_sub_cancel_right] using hFr) hvu huv
  exact ⟨hX, hrC, hX.snd.fst.exp, fun p _ => Real.exp_pos _, hproj, hrid⟩

end CriticalCollapse.GGGou2
