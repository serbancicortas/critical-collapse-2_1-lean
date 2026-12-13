module

public import CriticalCollapse.Proofs.B0x287.S1Sources
public import CriticalCollapse.Proofs.Reg41b.FullBridge
public import CriticalCollapse.Proofs.Rii153.EnergyRegion

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 Elem

/-- Graph node B0-REG41#S1-mixed-to-pure: the
actual Region II carrier supports the finite-order within-domain calculus, with no
regularity assumption on a solution needed for this geometric fact. -/
theorem s1Region_domain {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0) :
    Reg41LocalDomain (toUV n '' B0.regionII n Λ uIn) (toUV n '' B0.regionII n Λ uIn) := by
  have he : toUV n '' B0.regionII n Λ uIn = Rii153.sourceRegionIIV n (b0c n) Λ uIn := by
    ext p
    rw [reg41_region_iff (by omega) hΛ]
    simp only [Rii153.sourceRegionIIV, XiOde.regionII, mem_ofPred_eq, mem_Ico]
    have hc : Rii153.sourceVC n (b0c n) Λ p.1 = b0VC n Λ p.1 := rfl
    rw [hc]
    tauto
  obtain ⟨hU, hI, _⟩ := Rii153.sourceRegionIIV_calculus hn (b0c_sq_eq n hn) hΛ
  rw [← he] at hU hI
  exact ⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin, hU, hI⟩

section
variable {R S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R R)
variable {r l φ : ℝ × ℝ → ℝ}

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): finite C3/C4
wave fields with continuous pure jets and reciprocal radius have all coordinate jets. -/
theorem s1FullGood_fromPureSources (hps : ContDiffOn ℝ 3 φ R)
    (hls : ContDiffOn ℝ 3 l R) (hrs : ContDiffOn ℝ 4 r R)
    (hrn : ∀ p ∈ R, r p ≠ 0)
    (heG : EqOn (partialU R (partialV R φ)) (reg41G R r φ) R)
    (heHL : EqOn (partialU R (partialV R l)) (reg41HL R Λ l φ) R)
    (heHR : EqOn (partialU R (partialV R r)) (reg41HR Λ l r) R)
    (hpu : Reg41AlongGood R R S true 3 φ) (hpv : Reg41AlongGood R R S false 3 φ)
    (hlu : Reg41AlongGood R R S true 3 l) (hlv : Reg41AlongGood R R S false 3 l)
    (hru : Reg41AlongGood R R S true 4 r) (hrv : Reg41AlongGood R R S false 4 r)
    (hri : Reg41LocalExt R S (fun p => (r p)⁻¹)) :
    Reg41FullGood R R S 3 φ ∧ Reg41FullGood R R S 3 l ∧ Reg41FullGood R R S 4 r := by
  have hru0 : Reg41FullGood R R S 0 (partialU R r) := (reg41AlongGood_succ.1 hru).2 0 (by omega)
  have hrv0 : Reg41FullGood R R S 0 (partialV R r) := (reg41AlongGood_succ.1 hrv).2 0 (by omega)
  have hpu0 : Reg41FullGood R R S 0 (partialU R φ) := (reg41AlongGood_succ.1 hpu).2 0 (by omega)
  have hpv0 : Reg41FullGood R R S 0 (partialV R φ) := (reg41AlongGood_succ.1 hpv).2 0 (by omega)
  have hG0 := s1FullGood_G hd 0 (hrs.of_le (by norm_num)) (hps.of_le (by norm_num))
    hrn hri hru0 hrv0 hpu0 hpv0
  have hHL0 := s1FullGood_HL hd 0 Λ (hls.of_le (by norm_num)) (hps.of_le (by norm_num))
    (hlu 0 (by omega)) hpu0 hpv0
  have hHR0 := s1FullGood_HR hd 0 Λ (hls.of_le (by norm_num)) (hrs.of_le (by norm_num))
    (hlu 0 (by omega)) (hru 0 (by omega))
  have hp2 : Reg41FullGood R R S 2 φ :=
    s1FullGood_of_pure hd 0 (hps.of_le (by norm_num))
      (by simpa only [reg41Partial_true, reg41Partial_false] using heG)
      (reg41AlongGood_mono (by omega) hpu) (reg41AlongGood_mono (by omega) hpv) hG0
  have hl2 : Reg41FullGood R R S 2 l :=
    s1FullGood_of_pure hd 0 (hls.of_le (by norm_num))
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHL)
      (reg41AlongGood_mono (by omega) hlu) (reg41AlongGood_mono (by omega) hlv) hHL0
  have hr2 : Reg41FullGood R R S 2 r :=
    s1FullGood_of_pure hd 0 (hrs.of_le (by norm_num))
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHR)
      (reg41AlongGood_mono (by omega) hru) (reg41AlongGood_mono (by omega) hrv) hHR0
  have hri1 := s1FullGood_inv hd 1 hrn hri (hrs.of_le (by norm_num))
    (reg41FullGood_mono (by omega) hr2)
  have hru1 : Reg41FullGood R R S 1 (partialU R r) := by
    simpa only [reg41Partial_true] using hr2.2 true
  have hrv1 : Reg41FullGood R R S 1 (partialV R r) := by
    simpa only [reg41Partial_false] using hr2.2 false
  have hpu1 : Reg41FullGood R R S 1 (partialU R φ) := by
    simpa only [reg41Partial_true] using hp2.2 true
  have hpv1 : Reg41FullGood R R S 1 (partialV R φ) := by
    simpa only [reg41Partial_false] using hp2.2 false
  have hG1 := s1FullGood_G hd 1 (hrs.of_le (by norm_num)) (hps.of_le (by norm_num))
    hrn hri1 hru1 hrv1 hpu1 hpv1
  have hHL1 := s1FullGood_HL hd 1 Λ (hls.of_le (by norm_num)) (hps.of_le (by norm_num))
    (reg41FullGood_mono (by omega) hl2) hpu1 hpv1
  have hHR2 := s1FullGood_HR hd 2 Λ (hls.of_le (by norm_num)) (hrs.of_le (by norm_num)) hl2 hr2
  exact ⟨s1FullGood_of_pure hd 1 hps
      (by simpa only [reg41Partial_true, reg41Partial_false] using heG) hpu hpv hG1,
    s1FullGood_of_pure hd 1 hls
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHL) hlu hlv hHL1,
    s1FullGood_of_pure hd 2 hrs
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHR) hru hrv hHR2⟩

end

/-- Graph node B0-REG41#S1-mixed-to-pure,
continuity clause: on the original Region II, continuous pure jets and reciprocal
radius imply continuous extensions of every ordered partial through orders 3/3/4.
Only the exact finite C3/C4 hypotheses and the three solved wave equations are used. -/
theorem b0Reg41S1_extensions {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {r l φ : ℝ × ℝ → ℝ}
    (hps : ContDiffOn ℝ 3 φ (toUV n '' B0.regionII n Λ uIn))
    (hls : ContDiffOn ℝ 3 l (toUV n '' B0.regionII n Λ uIn))
    (hrs : ContDiffOn ℝ 4 r (toUV n '' B0.regionII n Λ uIn))
    (hrpos : ∀ p ∈ toUV n '' B0.regionII n Λ uIn, 0 < r p)
    (heG : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) φ))
      (reg41G (toUV n '' B0.regionII n Λ uIn) r φ) (toUV n '' B0.regionII n Λ uIn))
    (heHL : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) l))
      (reg41HL (toUV n '' B0.regionII n Λ uIn) Λ l φ) (toUV n '' B0.regionII n Λ uIn))
    (heHR : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) r))
      (reg41HR Λ l r) (toUV n '' B0.regionII n Λ uIn)) :
    let R := toUV n '' B0.regionII n Λ uIn
    let S := R ∪ coneC0minus uIn
    (∀ j ≤ 3, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j φ) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j φ) R)) →
    (∀ j ≤ 3, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j l) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j l) R)) →
    (∀ j ≤ 4, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j r) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j r) R)) →
    (∃ F, ContinuousOn F S ∧ EqOn F (fun p => (r p)⁻¹) R) →
    (∀ j ≤ 3, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w φ) R) ∧
    (∀ j ≤ 3, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w l) R) ∧
    (∀ j ≤ 4, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w r) R) := by
  intro R S hp hl hr hri
  obtain ⟨hp', hl', hr'⟩ := s1FullGood_fromPureSources (s1Region_domain hn hΛ)
    hps hls hrs (fun p hp => (hrpos p hp).ne') heG heHL heHR
    (fun j hj => (hp j hj).1) (fun j hj => (hp j hj).2)
    (fun j hj => (hl j hj).1) (fun j hj => (hl j hj).2)
    (fun j hj => (hr j hj).1) (fun j hj => (hr j hj).2) hri
  refine ⟨?_, ?_, ?_⟩
  · intro j hj w
    exact reg41FullGood_word j 0 (reg41FullGood_mono (by omega) hp') w
  · intro j hj w
    exact reg41FullGood_word j 0 (reg41FullGood_mono (by omega) hl') w
  · intro j hj w
    exact reg41FullGood_word j 0 (reg41FullGood_mono (by omega) hr') w

end CriticalCollapse.B0x287
