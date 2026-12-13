module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditFinalScalarSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1804):
the full source conclusion at one positive U,C chosen before both canonical
signs, initial times, fields and points. All predecessors, boundary traces
and higher regularity are instantiated internally on the actual source. -/
theorem dV2Phi_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q) p =
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)-
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (fun q => (1/(2*Real.sqrt (R q)))*partialV P R q*partialU P Φ q) (t,p.2)) ∧
      (∀ p ∈ P,
        |partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ C*|p.2|^((n:ℝ)-2)) ∧
      (∃ T₀ : ℝ × ℝ → ℝ, ContinuousOn T₀ (P ∪ coneC0Minus uIn) ∧
        EqOn T₀ (fun p => partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) P ∧ (∀ p ∈ coneC0Minus uIn, T₀ p = 0)) ∧
      (∀ p ∈ P,
        |Real.sqrt (R p)*partialV P (partialV P Φ) p| ≤ C*(|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+5/2)) ∧
        |partialU P (partialV P (partialV P Φ)) p| ≤
          C*(|p.1|^(-(3/2):ℝ)*|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+1))) ∧
      ∃ S₀ M₀ : ℝ × ℝ → ℝ, ContinuousOn S₀ (P ∪ coneC0Minus uIn) ∧
        EqOn S₀ (partialV P (partialV P Φ)) P ∧ ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧
        EqOn M₀ (partialU P (partialV P (partialV P Φ))) P := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := dV2Phi_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := dV2Phi_fixedC n hn Λ hΛ A hA (-cp) hm
  refine ⟨min UP UN,lt_min hUP hUN,max CP CN,hCP.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R Φ
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω2 r φ hSol hData hCurve
    have hCC : CP ≤ max CP CN := le_max_left _ _
    refine ⟨H.1,?_,H.2.2.1,?_,H.2.2.2.2⟩
    · intro p hpP
      exact (H.2.1 p hpP).trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · intro p hpP
      exact ⟨(H.2.2.2.1 p hpP).1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)),
        (H.2.2.2.1 p hpP).2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))⟩
  · have H := HN uIn huN Ω2 r φ hSol hData hCurve
    have hCC : CN ≤ max CP CN := le_max_right _ _
    refine ⟨H.1,?_,H.2.2.1,?_,H.2.2.2.2⟩
    · intro p hpP
      exact (H.2.1 p hpP).trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · intro p hpP
      exact ⟨(H.2.2.2.1 p hpP).1.trans (mul_le_mul_of_nonneg_right hCC (by positivity)),
        (H.2.2.2.1 p hpP).2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))⟩

end CriticalCollapse.RiiOwnerB.AuditFix
