module

public import CriticalCollapse.Proofs.RiiOwnerB.C0XClosedSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set

/-- Graph nodes RII-C0B and RII-C0X (RII-MAIN-GAPS §§5.2,5.5): both
complete conclusions on the same actual fields, at one common coefficient.
The standing curve coefficient A precedes all output choices. -/
theorem c0Contracts_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      (0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          (C⁻¹ * |p.1| ≤ R p ∧ R p ≤ C * |p.1|) ∧
          (C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              O p / partialV (regionIIV n c Λ uIn) R p ∧
            O p / partialV (regionIIV n c Λ uIn) R p ≤
              C * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (regionIIV n c Λ uIn) R p ∧
            partialV (regionIIV n c Λ uIn) R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
          |partialU (regionIIV n c Λ uIn) R p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
        ∃ r0 ru0 : ℝ × ℝ → ℝ,
          ContinuousOn r0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          ContinuousOn ru0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn r0 R ((regionIIV n c Λ uIn)) ∧
          EqOn ru0 (partialU ((regionIIV n c Λ uIn)) R) ((regionIIV n c Λ uIn)) ∧
          ∀ p ∈ coneC0Minus uIn,
            (C⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C * |p.1|) ∧
            |ru0 p + 1 / 2| ≤ C * |p.1| ^ 2) ∧
      (0 < C ∧
        ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
          EqOn r0 R (regionIIV n c Λ uIn) ∧
          ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn h0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          ContinuousOn Ω0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn q0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn γ0 (fun p => O p / partialV (regionIIV n c Λ uIn) R p) (regionIIV n c Λ uIn) ∧ EqOn h0 (partialV (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn) ∧
          EqOn Ω0 O (regionIIV n c Λ uIn) ∧ EqOn q0 (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn) ∧
          (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
          (∀ p ∈ (regionIIV n c Λ uIn ∪ coneC0Minus uIn),
            (C⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C * |p.1|) ∧
            (C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
              γ0 p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
            (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
              h0 p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
            (C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C * |p.1| ^ (c ^ 2)))) := by
  obtain ⟨U,hU,B,hB,HB⟩ := RiiOwnerB.riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  let C := 4+B
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hC4 : 4 ≤ C := by dsimp [C]; linarith
  have hCiB : C⁻¹ ≤ B⁻¹ := inv_anti₀ hB hBC
  have hCi4 : C⁻¹ ≤ (1/4:ℝ) := by
    simpa only [one_div] using (inv_le_inv₀ hC (by norm_num : (0:ℝ)<4)).2 hC4
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O
  have Hjoint := HB c hc uIn huIn Ω2 r φ hSol hData hCurve
  obtain ⟨H,R0,U0,hRc,hRe,hUc,hUe,hbd⟩ := Hjoint.1
  have hlow {x y : ℝ} (hx : 0 ≤ x) (hy : B⁻¹*x ≤ y) : C⁻¹*x ≤ y :=
    (mul_le_mul_of_nonneg_right hCiB hx).trans hy
  have hupp {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ B*x) : y ≤ C*x :=
    hy.trans (mul_le_mul_of_nonneg_right hBC hx)
  have hrad {x y : ℝ} (hx : 0 ≤ x) (hl : x/4 ≤ y) (hu : y ≤ x) :
      C⁻¹*x ≤ y ∧ y ≤ C*x := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hCi4 hx).trans (by linarith only [hl])
    · exact hu.trans (by nlinarith only [hx,hC4])
  refine ⟨?_,?_⟩
  · refine ⟨hC,?_,R0,U0,hRc,hUc,hRe,hUe,?_⟩
    · intro p hp
      have h := H p hp
      refine ⟨hrad (abs_nonneg _) h.1.1 h.1.2.1,?_,?_,?_,?_,?_⟩
      · simpa only [Real.rpow_natCast] using
          And.intro (hlow (by positivity) h.2.1.1) (hupp (by positivity) h.2.1.2)
      · exact ⟨hlow (by positivity) h.2.2.1.1,hupp (by positivity) h.2.2.1.2⟩
      · exact ⟨hlow (by positivity) h.2.2.2.1.1,hupp (by positivity) h.2.2.2.1.2⟩
      · simpa only [Real.rpow_natCast] using hupp (sq_nonneg |p.1|) h.2.2.2.2.1
      · exact hupp (by positivity) h.2.2.2.2.2
    · intro p hp
      have h := hbd p (Or.inr hp)
      refine ⟨hrad (abs_nonneg _) h.1 h.2.1,?_⟩
      simpa only [Real.rpow_natCast] using hupp (sq_nonneg |p.1|) h.2.2.2

  · obtain ⟨RX,G,V,W,M,hRXc,eRX,hRXbd,hGc,eG,hGpos,hVc,eV,hVpos,hWc,eW,hWpos,hMc,eM,hbdX⟩ := Hjoint.2
    refine ⟨hC,RX,G,V,(fun p => W p^2),M,eRX,hGc,hVc,hWc.pow 2,hMc,eG,eV,?_,eM,?_,?_⟩
    · intro p hp
      dsimp only
      rw [eW hp,Real.sq_sqrt]
      exact ((mul_pos (inv_pos.mpr hB) (Real.rpow_pos_of_pos
        (abs_pos.mpr ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne) _)).trans_le (H p hp).2.2.2.1.1).le
    · intro p hp
      exact ⟨hGpos p (Or.inr hp),hVpos p (Or.inr hp),sq_pos_of_pos (hWpos p (Or.inr hp))⟩
    · intro p hp
      have hh := hbdX p hp
      have hr := hRXbd p hp
      refine ⟨hrad (abs_nonneg _) hr.1 hr.2.1,?_,?_,?_⟩
      · simpa only [Real.rpow_natCast] using
          And.intro (hlow (by positivity) hh.1.1) (hupp (by positivity) hh.1.2)
      · exact ⟨hlow (by positivity) hh.2.1.1,hupp (by positivity) hh.2.1.2⟩
      · exact ⟨hlow (by positivity) hh.2.2.1,hupp (by positivity) hh.2.2.2⟩

end CriticalCollapse.B0ChainARecovery.Prio2
