module

public import CriticalCollapse.Proofs.GGGou2.Full

@[expose] public section

namespace CriticalCollapse.CtxSmall

open Set Goursat GGGou2

/-- Graph node CTX-GOU (extended by
): persistence on the whole closed rectangle, in
any quadrant and at every k >= 2, under exactly the source integral system
and edge orders. Every differentiability assertion is within its domain. -/
theorem ctxGou {Λ u₀ u₁ v₀ v₁ r₀ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hsol : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u,v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀,v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (X (u,v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (X (u₀,v)).1) (uIcc v₀ v₁)) :
    ContDiffOn ℝ k X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun p => (X p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  have h := ggGou_full hu hv hsol (fun p hp => hr₀.trans_le (hr p hp))
    k hk hXB hXL hrB hrL
  exact ⟨h.1,h.2.1⟩

/-- Graph node CTX-GOU: the actual GT-10 fixed-point identity and its C1 identification
imply (H1)-(H2), with canonical within-rectangle partials. This bridge
assumes no higher differentiability or global extension of the fields. -/
theorem ctxGou_integral_of_fixedPoint {Λ u₀ u₁ v₀ v₁ : ℝ}
    {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hX : ContDiffOn ℝ 1 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasFDerivWithinAt X (dUV (A p) (B p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p)
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      goursatMap u₀ v₀ XB XB' XL XL'
        (fun Y => waveF Λ Y.1 Y.2.1 Y.2.2) (fun p => (X p,A p,B p)) p =
        (X p,A p,B p)) : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _)) (rectangle_interior_nonempty hu hv)
  have hA : ∀ p ∈ Q, vectorU Q X p = A p := by
    intro p hp
    rw [vectorU, (hd p hp).fderivWithin (hQ p hp)]
    simp
  have hB : ∀ p ∈ Q, vectorV Q X p = B p := by
    intro p hp
    rw [vectorV, (hd p hp).fderivWithin (hQ p hp)]
    simp
  have hAf : ∀ p ∈ Q, A p = XB' p.1 +
      ∫ t in v₀..p.2, waveF Λ (X (p.1,t)) (A (p.1,t)) (B (p.1,t)) := by
    intro p hp
    exact (congrArg (fun Y => Y.2.1) (hfix p hp)).symm
  have hBf : ∀ p ∈ Q, B p = XL' p.2 +
      ∫ s in u₀..p.1, waveF Λ (X (s,p.2)) (A (s,p.2)) (B (s,p.2)) := by
    intro p hp
    exact (congrArg (fun Y => Y.2.2) (hfix p hp)).symm
  refine ⟨hX,?_,?_⟩
  · intro p hp
    rw [hA p hp, hA (p.1,v₀) ⟨hp.1,left_mem_uIcc⟩,
      hAf p hp, hAf (p.1,v₀) ⟨hp.1,left_mem_uIcc⟩]
    simp only [intervalIntegral.integral_same,add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' := (uIcc_subset_uIcc left_mem_uIcc hp.2) ht
    change waveF Λ (X (p.1,t)) (A (p.1,t)) (B (p.1,t)) =
      waveF Λ (X (p.1,t)) (vectorU Q X (p.1,t)) (vectorV Q X (p.1,t))
    rw [hA (p.1,t) ⟨hp.1,ht'⟩,hB (p.1,t) ⟨hp.1,ht'⟩]
  · intro p hp
    rw [hB p hp, hB (u₀,p.2) ⟨left_mem_uIcc,hp.2⟩,
      hBf p hp, hBf (u₀,p.2) ⟨left_mem_uIcc,hp.2⟩]
    simp only [intervalIntegral.integral_same,add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := (uIcc_subset_uIcc left_mem_uIcc hp.1) hs
    change waveF Λ (X (s,p.2)) (A (s,p.2)) (B (s,p.2)) =
      waveF Λ (X (s,p.2)) (vectorU Q X (s,p.2)) (vectorV Q X (s,p.2))
    rw [hA (s,p.2) ⟨hs',hp.2⟩,hB (s,p.2) ⟨hs',hp.2⟩]

/-- Graph node CTX-GOU (GG-GOU extension): the identified GT-10 C1 fixed point with
C^k edge data and C^(k+1) radius data has those orders on the whole Q.
There is no shrinking, no restriction on the quadrant, and no additional
higher-order premise on the fixed point. -/
theorem ctxGou_fixedPoint {Λ u₀ u₁ v₀ v₁ r₀ : ℝ}
    {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hX : ContDiffOn ℝ 1 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasFDerivWithinAt X (dUV (A p) (B p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p)
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      goursatMap u₀ v₀ XB XB' XL XL'
        (fun Y => waveF Λ Y.1 Y.2.1 Y.2.2) (fun p => (X p,A p,B p)) p =
        (X p,A p,B p))
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u,v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀,v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (X (u,v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (X (u₀,v)).1) (uIcc v₀ v₁)) :
    ContDiffOn ℝ k X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun p => (X p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
  ctxGou hu hv hr₀ (ctxGou_integral_of_fixedPoint hu hv hX hd hfix)
    hr k hk hXB hXL hrB hrL

end CriticalCollapse.CtxSmall
