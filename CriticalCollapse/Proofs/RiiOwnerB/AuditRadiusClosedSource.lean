module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditIncomingRadiusClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.AuditOutgoingRadiusClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1783–1791): both complete second-radius estimates and extensions
at a fixed canonical sign, with one common source coefficient. -/
theorem radiusSecond_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialV P (partialV P R) p| ≤ C *
          (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
            (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
            |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        |partialU P (partialU P R) p| ≤ C * |p.1|) ∧
      ∃ VV₀ UU₀ : ℝ × ℝ → ℝ,
        ContinuousOn VV₀ (P ∪ coneC0Minus uIn) ∧ EqOn VV₀ (partialV P (partialV P R)) P ∧
        ContinuousOn UU₀ (P ∪ coneC0Minus uIn) ∧ EqOn UU₀ (partialU P (partialU P R)) P := by
  obtain ⟨UV,hUV,CV,hCV,HV⟩ := outgoingRadius_fixedC n hn Λ hΛ A hA c hc
  obtain ⟨UU,hUU,CU,hCU,HU⟩ := incomingRadius_fixedC n hn Λ hΛ A hA c hc
  refine ⟨min UV UU,lt_min hUV hUU,max CV CU,hCV.trans_le (le_max_left _ _),?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve P R
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1,min_le_left UV UU],huIn.2⟩
  have huU : uIn ∈ Ico (-UU) 0 := ⟨by linarith [huIn.1,min_le_right UV UU],huIn.2⟩
  have HV' := HV uIn huV Ω2 r φ hSol hData hCurve
  have HU' := HU uIn huU Ω2 r φ hSol hData hCurve
  obtain ⟨VV,hVV,eVV⟩ := HV'.2
  obtain ⟨UU,hUU,eUU⟩ := HU'.2
  refine ⟨?_,VV,UU,hVV,eVV,hUU,eUU⟩
  intro p hp
  exact ⟨(HV'.1 p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (HU'.1 p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg p.1))⟩

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1783–1791): both precise source estimates and both joint
extensions, at common U,C before both canonical signs and all times/fields.
No second-radius, trace, scalar or lapse predecessor is assumed. -/
theorem radiusSecond_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialV P (partialV P R) p| ≤ C *
          (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
            (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
            |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        |partialU P (partialU P R) p| ≤ C * |p.1|) ∧
      ∃ VV₀ UU₀ : ℝ × ℝ → ℝ,
        ContinuousOn VV₀ (P ∪ coneC0Minus uIn) ∧ EqOn VV₀ (partialV P (partialV P R)) P ∧
        ContinuousOn UU₀ (P ∪ coneC0Minus uIn) ∧ EqOn UU₀ (partialU P (partialU P R)) P := by
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := radiusSecond_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := radiusSecond_fixedC n hn Λ hΛ A hA (-cp) hm
  refine ⟨min UP UN,lt_min hUP hUN,max CP CN,hCP.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩
  have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
  rcases hs with rfl | rfl
  · have H := HP uIn huP Ω2 r φ hSol hData hCurve
    refine ⟨?_,H.2⟩
    intro p hpP
    exact ⟨(H.1 p hpP).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (H.1 p hpP).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg p.1))⟩
  · have H := HN uIn huN Ω2 r φ hSol hData hCurve
    refine ⟨?_,H.2⟩
    intro p hpP
    exact ⟨(H.1 p hpP).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      (H.1 p hpP).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg p.1))⟩

end CriticalCollapse.RiiOwnerB.AuditFix
