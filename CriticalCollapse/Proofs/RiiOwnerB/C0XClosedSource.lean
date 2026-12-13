module

public import CriticalCollapse.Proofs.RiiOwnerB.C0Extension
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseBound

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the complete source C0B and
C0X conclusions hold at one coefficient and cutoff before both signs and
all actual source solutions. The outgoing logarithmic lapse bound is
proved from source inputs; no missing extension is a premise. -/
theorem riiC0BAndC0X_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C₀ > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      ((∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) ∧
      (∃ R_X G₀ V₀ W₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn R_X (P ∪ coneC0Minus uIn) ∧ EqOn R_X R P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, |p.1| / 4 ≤ R_X p ∧ R_X p ≤ |p.1| ∧ 0 < R_X p) ∧
      ContinuousOn G₀ (P ∪ coneC0Minus uIn) ∧
      EqOn G₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < G₀ p) ∧
      ContinuousOn V₀ (P ∪ coneC0Minus uIn) ∧ EqOn V₀ (partialV P R) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < V₀ p) ∧
      ContinuousOn W₀ (P ∪ coneC0Minus uIn) ∧ EqOn W₀ (fun p => Real.sqrt (O p)) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < W₀ p) ∧
      ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧ EqOn M₀ (partialU P (partialV P R)) P ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ G₀ p ∧
          G₀ p ≤ C₀ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ V₀ p ∧
          V₀ p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ W₀ p ^ 2 ∧ W₀ p ^ 2 ≤ C₀ * |p.1| ^ (c ^ 2))) := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨UV,hUV,B,hB,HV⟩ := riiDvphiB_of_centerData n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let q := (2*(n:ℝ)-1)/(2*n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2*(n:ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2*(n:ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := outgoingLapse_bound_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := outgoingLapse_bound_fixedC n hn Λ hΛ A hA (-cp) hm
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UV,UG,UP,UN] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C0,hC0,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R O
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1,HU UV (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,HU UN (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HB := HC c hc uIn huC Ω2 r φ hSol hData hCurve
  have Hφ := HV c hc uIn huV Ω2 r φ hSol hData hCurve
  obtain ⟨_,_,hRII,_,_⟩ := HG c hc uIn huG Ω2 r φ hSol hData hCurve
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hLog : ∀ p ∈ P, |partialV P (fun q => Real.log (O q)) p| ≤ max CP CN := by
    have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
    rcases hs with rfl | rfl
    · intro p hpP
      exact ((HP uIn huP Ω2 r φ hSol hData hCurve p hpP).2).trans (le_max_left _ _)
    · intro p hpP
      exact ((HN uIn huN Ω2 r φ hSol hData hCurve p hpP).2).trans (le_max_right _ _)
  exact ⟨HB,c0X_of_log_lapse_bound hn hc hΛ hu1 hC0 hB
    (hCP.le.trans (le_max_left _ _)) O R (fun p => φ (Eiib299.chartW n p)) hchart HB Hφ hLog⟩

end CriticalCollapse.RiiOwnerB
