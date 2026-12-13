module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseSecondFixed

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1806--1764): all three precise source bounds and both joint
continuous extensions, with common U,C before either sign, time and fields.
All predecessors and the actual matching trace are instantiated internally. -/
theorem mainPropositionRegionII_lapseSecondDerivatives (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (c^2) + |p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ)) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) (uC,p.2)| ≤ C *
            |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (2*c^2+2) + |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          let l := fun q => Real.log (O q)
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) ∧ EqOn G (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := lapseSecond_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := lapseSecond_fixedC n hn Λ hΛ A hA (-cp) hm
  have hC : 0 < max CP CN := hCP.trans_le (le_max_left _ _)
  refine ⟨min UP UN,lt_min hUP hUN,max CP CN,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω2 r φ hSol hData hCurve
    have hCC := le_max_left CP CN
    refine ⟨hC,?_,H.2.2⟩
    intro p hpP
    refine ⟨(H.2.1 p hpP).1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)),?_,
      (H.2.1 p hpP).2.2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))⟩
    exact (H.2.1 p hpP).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity))
  · have H := HN uIn huN Ω2 r φ hSol hData hCurve
    have hCC := le_max_right CP CN
    refine ⟨hC,?_,H.2.2⟩
    intro p hpP
    refine ⟨(H.2.1 p hpP).1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)),?_,
      (H.2.1 p hpP).2.2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))⟩
    exact (H.2.1 p hpP).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity))

end CriticalCollapse.B0ChainARecovery.Prio2
