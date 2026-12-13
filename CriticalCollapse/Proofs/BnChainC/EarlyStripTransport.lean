module

public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Geom

/-- Graph nodes BNCD-THM and BNC-D (BNCD-CLOSE §§3.5–3.7):
transport the second and third ingoing jets through the early polygon.
The top edge of each integration rectangle is either on the outgoing
cone or inside the closed near-centre strip. The rectangles stay
uniformly away from the centre. The output uses ambient derivatives
and includes the closed early-strip endpoint. -/
theorem bncdThm_transport_from_near_centre_and_cone
    {Λ a m δ L B A : ℝ} {J : Set ℝ} {c s X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hDomain : ∀ ε ∈ J, a < c ε ∧ c ε ≤ s ε ∧ s ε ≤ X ε ∧ c ε-a ≤ L) :
    let D := fun ε => kM a (c ε) (X ε)
    let T := fun ε => kM a (c ε) (s ε)
    let ω := fun ε q => Real.log (Ω ε q)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ q ∈ T ε, m*(q.2-q.1) ≤ r ε q) →
    (∀ ε ∈ J, ∀ q ∈ T ε,
      |r ε q| ≤ B ∧ |Ω ε q| ≤ B ∧
      ∀ f ∈ [r ε,φ ε,ω ε], |partialU (D ε) f q| + |partialV (D ε) f q| ≤ B) →
    (∀ ε ∈ J, ∀ q ∈ T ε, (q.1 = c ε ∨ q.2-q.1 ≤ δ) →
      ∀ k : ℕ, 2 ≤ k → k ≤ 3 →
        |((partialV (D ε))^[k] (r ε)) q| + |((partialV (D ε))^[k] (φ ε)) q| +
          |((partialV (D ε))^[k] (ω ε)) q| ≤ A) →
    ∃ K > 0, ∀ ε ∈ J, ∀ p ∈ T ε, δ ≤ p.2-p.1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (D ε))^[j] (r ε)) p|+|((partialV (D ε))^[j] (φ ε)) p|+
          |((partialV (D ε))^[j] (ω ε)) p| ≤ K) ∧
        |((partialV (D ε))^[j] (Ω ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (D ε) ((partialV (D ε))^[j] (r ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (φ ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (ω ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (Ω ε)) p| ≤ K) := by
  intro D T ω hSol hRadius hFirst hInitial
  obtain ⟨K,hK,hTransport⟩ := BnChainB.bncdALG_ambient_rectangle
    Λ (m*(δ/4)) B A L (mul_pos hm (by linarith)) hB hA
  refine ⟨K,hK,?_⟩
  intro ε hε p hp hGap
  obtain ⟨hac,hcs,hsX,hLen⟩ := hDomain ε hε
  let b := min (c ε) (p.2-δ/2)
  let l := p.2-δ/4
  have hab : a < b := lt_min hac (by linarith [hp.1])
  have hbc : b ≤ c ε := min_le_left _ _
  have hbl : b + δ/4 ≤ l := by
    dsimp [b,l]
    linarith [min_le_right (c ε) (p.2-δ/2)]
  have hpl : l < p.2 := by dsimp [l]; linarith
  let Q := Icc a b ×ˢ Icc l p.2
  have hQ : Q ⊆ T ε := by
    intro q hq
    exact ⟨hq.1.1,hq.1.2.trans hbc,by linarith [hq.1.2,hq.2.1],hq.2.2.trans hp.2.2.2⟩
  have hTD : T ε ⊆ D ε := fun q hq =>
    ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hsX⟩
  have hpQ : p ∈ Q := ⟨⟨hp.1,le_min hp.2.1 (by linarith)⟩,hpl.le,le_rfl⟩
  refine hTransport a b l p.2 (D ε) (Ω ε) (r ε) (φ ε) hab hpl
    ((sub_le_sub_right hbc _).trans hLen) (hSol ε hε) (hQ.trans hTD) ?_ ?_ ?_ ?_ p hpQ
  · intro q hq
    exact (mul_le_mul_of_nonneg_left (by linarith [hq.1.2,hq.2.1]) hm.le).trans
      (hRadius ε hε q (hQ hq))
  · intro q hq
    obtain ⟨hr,hΩ,hF⟩ := hFirst ε hε q (hQ hq)
    have hR := hF (r ε) (by simp)
    have hru := le_of_add_le_of_nonneg_left hR (abs_nonneg _)
    have hrv := le_of_add_le_of_nonneg_right hR (abs_nonneg _)
    have hφ := hF (φ ε) (by simp)
    have hω := hF (ω ε) (by simp)
    exact ⟨hr,hΩ,hru,le_of_add_le_of_nonneg_left hφ (abs_nonneg _),hrv,
      le_of_add_le_of_nonneg_right hφ (abs_nonneg _),
      le_of_add_le_of_nonneg_right hω (abs_nonneg _)⟩
  · intro q hq
    exact le_of_add_le_of_nonneg_left ((hFirst ε hε q (hQ hq)).2.2 (ω ε) (by simp))
      (abs_nonneg _)
  · intro v hv k hk hk'
    have hTop : (b,v) ∈ Q := ⟨⟨hab.le,le_rfl⟩,hv⟩
    apply hInitial ε hε (b,v) (hQ hTop) _ k hk hk'
    rcases le_total (c ε) (p.2-δ/2) with hc | hc
    · exact Or.inl (min_eq_left hc)
    · right
      change v-b ≤ δ
      dsimp [b]
      rw [min_eq_right hc]
      linarith [hv.2]

end CriticalCollapse.BnChainC
