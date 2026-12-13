module

public import CriticalCollapse.Proofs.RrChainA.ClippedRadiusTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GarfExact Ria279

/-- R63B-3, RR-63B-STEPS L144–147: the local radius rows hold on every
available set closed under clipped pasts. The preliminary radius/lapse
bounds, normalized centre values and the cone error supply the three
transports. Both branches of the subcritical incoming and radius
weights are retained. -/
theorem r63b3_clippedRadiusRows
    {D S : Set (ℝ × ℝ)} {Λ seam d A F : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD : S ⊆ D) (hneg : S ⊆ D0) (hseam : ∀ p ∈ S, p.1 ≤ seam)
    (hclosure : S ⊆ closure (interior D))
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hd : 0 ≤ d) (hd1 : d < 1) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hc : ∀ t, (t,t) ∈ S → r (t,t) = 0 ∧ partialU D r (t,t) = -(1/2) ∧
      partialV D r (t,t) = 1/2)
    (hr : ∀ p ∈ S, 0 ≤ r p ∧ r p ≤ p.2-p.1)
    (hΩ : ∀ p ∈ S, Ω p ≤ A*(|p.1|/|p.2|)^d)
    (hEdge : ∀ p ∈ S, seam < p.2 →
      |partialV D r (seam,p.2)-1/2| ≤ F*((p.2-p.1)^2*(|p.1|/|p.2|)^d)) :
    let B := |Λ| * A/2
    let C := F+B
    ∀ p ∈ S,
      |partialV D r p-1/2| ≤ C*((p.2-p.1)^2*(|p.1|/|p.2|)^d) ∧
      |partialU D r p+1/2| ≤ B*min ((p.2-p.1)^2*(|p.1|/|p.2|)^d)
        ((p.2-p.1)*|p.1|/(1-d)) ∧
      |r p-(p.2-p.1)/2| ≤ C*min ((p.2-p.1)^3*(|p.1|/|p.2|)^d)
        ((p.2-p.1)^2*|p.1|/(1-d)) := by
  intro B C
  have hC : 0 ≤ C := add_nonneg hF (by dsimp [B]; positivity)
  have hseg (p : ℝ × ℝ) (hp : p ∈ S) (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      (p.1,t) ∈ S := hPast p hp ⟨le_rfl,le_min ht.1 (hseam p hp),ht.2⟩
  have hV (p : ℝ × ℝ) (hp : p ∈ S) :
      |partialV D r p-1/2| ≤ C*((p.2-p.1)^2*(|p.1|/|p.2|)^d) := by
    have hpast := hPast p hp
    have hDpast := hpast.trans hD
    have hb := r63b3_clippedRadiusV hs (hneg hp).1 (hseam p hp) (hneg hp).2 hd hA hDpast
      (fun q hq => hr q (hpast hq)) (fun q hq => hΩ q (hpast hq))
    have hEdge' : |partialV D r (min p.2 seam,p.2)-1/2| ≤
        F*((p.2-p.1)^2*(|p.1|/|p.2|)^d) := by
      by_cases he : p.2 ≤ seam
      · have hcc : (p.2,p.2) ∈ S := hpast ⟨(hneg hp).1,le_min le_rfl he,le_rfl⟩
        rw [min_eq_left he,(hc p.2 hcc).2.2,sub_self,abs_zero]
        positivity
      · rw [min_eq_right (le_of_lt (lt_of_not_ge he))]
        exact hEdge p hp (lt_of_not_ge he)
    have h := hb.trans (add_le_add hEdge' (le_refl _))
    simpa only [Prod.mk.eta, C, B, add_mul] using h
  intro p hp
  have hDseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) := hD (hseg p hp t ht)
  have hCen := hc p.1 (hseg p hp p.1 ⟨le_rfl,(hneg hp).1⟩)
  refine ⟨hV p hp,?_,?_⟩
  · exact r63b3_clippedRadiusU hs (hneg hp).1 (hneg hp).2 hd hd1 hA hDseg
      (fun t ht => hclosure (hseg p hp t ht)) hCen.2.1
      (fun t ht => hr _ (hseg p hp t ht)) (fun t ht => hΩ _ (hseg p hp t ht))
  · exact r63b3_clippedRadiusError hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      (hneg hp).1 (hneg hp).2 hd hd1 hC hDseg hCen.1
      (fun t ht => hV _ (hseg p hp t ht))

end CriticalCollapse.RrChainA
