module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE section 3.1 (T1): each point of the closed real-power first
strip has exactly one horizontal matching point on its actual curve.
This includes the corner and both closed edges and uses real beta. -/
theorem realFirstStrip_matchingPoint {uIn uE K β : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) {p : ℝ × ℝ}
    (hp : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)}) :
    ∃! s : ℝ, s ∈ Icc p.1 uE ∧ -(K*|s|^β) = p.2 := by
  have hc : ContinuousOn (fun s : ℝ => -(K*|s|^β)) (Icc p.1 uE) :=
    (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr hβ.le))).neg.continuousOn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hp.2.1 hc ⟨hp.2.2.1,hp.2.2.2⟩
  refine ⟨s,⟨hs,he⟩,?_⟩
  intro t ht
  have hsm (x y : ℝ) (hx : x < 0) (hy : y < 0) (hxy : x < y) :
      -(K*|x|^β) < -(K*|y|^β) := by
    have ha : |y| < |x| := by rw [abs_of_neg hx,abs_of_neg hy]; linarith
    have hh := Real.rpow_lt_rpow (abs_nonneg y) ha hβ
    nlinarith
  have hs0 : s < 0 := hs.2.trans_lt huE
  have ht0 : t < 0 := ht.1.2.trans_lt huE
  rcases lt_trichotomy t s with hh | hh | hh
  · have := hsm t s ht0 hs0 hh
    linarith [ht.2,he]
  · exact hh
  · have := hsm s t hs0 ht0 hh
    linarith [ht.2,he]

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE sections 3.1 and 4.4: the full horizontal segment from a point
to its unique matching curve point stays in the original closed strip. -/
theorem realFirstStrip_horizontal {uIn uE K β : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) {p : ℝ × ℝ} {s : ℝ}
    (hp : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)})
    (hs : s ∈ Icc p.1 uE) (he : -(K*|s|^β) = p.2) :
    s < 0 ∧ ∀ t ∈ Icc p.1 s,
      (t,p.2) ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)} := by
  have hs0 : s < 0 := hs.2.trans_lt huE
  refine ⟨hs0,?_⟩
  intro t ht
  have ht0 : t < 0 := ht.2.trans_lt hs0
  have ha : |s| ≤ |t| := by rw [abs_of_neg hs0,abs_of_neg ht0]; linarith [ht.2]
  have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg s) ha hβ.le) hK.le
  exact ⟨hp.1.trans ht.1,ht.2.trans hs.2,by linarith [he],hp.2.2.2⟩

end CriticalCollapse.EpsChainB
