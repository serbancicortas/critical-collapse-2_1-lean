module

public import CriticalCollapse.Proofs.B0x287.S1

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

section
variable {R S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R R)
variable {r l φ : ℝ × ℝ → ℝ}

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
order two requires only pure jets through order two. -/
theorem s1FullGood_orderTwo (hps : ContDiffOn ℝ 2 φ R)
    (hls : ContDiffOn ℝ 2 l R) (hrs : ContDiffOn ℝ 2 r R)
    (hrn : ∀ p ∈ R, r p ≠ 0)
    (heG : EqOn (partialU R (partialV R φ)) (reg41G R r φ) R)
    (heHL : EqOn (partialU R (partialV R l)) (reg41HL R Λ l φ) R)
    (heHR : EqOn (partialU R (partialV R r)) (reg41HR Λ l r) R)
    (hpu : Reg41AlongGood R R S true 2 φ) (hpv : Reg41AlongGood R R S false 2 φ)
    (hlu : Reg41AlongGood R R S true 2 l) (hlv : Reg41AlongGood R R S false 2 l)
    (hru : Reg41AlongGood R R S true 2 r) (hrv : Reg41AlongGood R R S false 2 r)
    (hri : Reg41LocalExt R S (fun p => (r p)⁻¹)) :
    Reg41FullGood R R S 2 φ ∧ Reg41FullGood R R S 2 l ∧ Reg41FullGood R R S 2 r := by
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
  exact ⟨hp2,hl2,hr2⟩

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342):
order three requires only pure jets through order three, including for radius. -/
theorem s1FullGood_orderThree (hps : ContDiffOn ℝ 3 φ R)
    (hls : ContDiffOn ℝ 3 l R) (hrs : ContDiffOn ℝ 3 r R)
    (hrn : ∀ p ∈ R, r p ≠ 0)
    (heG : EqOn (partialU R (partialV R φ)) (reg41G R r φ) R)
    (heHL : EqOn (partialU R (partialV R l)) (reg41HL R Λ l φ) R)
    (heHR : EqOn (partialU R (partialV R r)) (reg41HR Λ l r) R)
    (hpu : Reg41AlongGood R R S true 3 φ) (hpv : Reg41AlongGood R R S false 3 φ)
    (hlu : Reg41AlongGood R R S true 3 l) (hlv : Reg41AlongGood R R S false 3 l)
    (hru : Reg41AlongGood R R S true 3 r) (hrv : Reg41AlongGood R R S false 3 r)
    (hri : Reg41LocalExt R S (fun p => (r p)⁻¹)) :
    Reg41FullGood R R S 3 φ ∧ Reg41FullGood R R S 3 l ∧ Reg41FullGood R R S 3 r := by
  obtain ⟨hp2,hl2,hr2⟩ := s1FullGood_orderTwo hd
    (hps.of_le (by norm_num)) (hls.of_le (by norm_num)) (hrs.of_le (by norm_num)) hrn heG heHL heHR
    (reg41AlongGood_mono (by omega) hpu) (reg41AlongGood_mono (by omega) hpv)
    (reg41AlongGood_mono (by omega) hlu) (reg41AlongGood_mono (by omega) hlv)
    (reg41AlongGood_mono (by omega) hru) (reg41AlongGood_mono (by omega) hrv) hri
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
  have hHR1 := s1FullGood_HR hd 1 Λ (hls.of_le (by norm_num)) (hrs.of_le (by norm_num))
    (reg41FullGood_mono (by omega) hl2) (reg41FullGood_mono (by omega) hr2)
  exact ⟨s1FullGood_of_pure hd 1 hps
      (by simpa only [reg41Partial_true, reg41Partial_false] using heG) hpu hpv hG1,
    s1FullGood_of_pure hd 1 hls
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHL) hlu hlv hHL1,
    s1FullGood_of_pure hd 1 hrs
      (by simpa only [reg41Partial_true, reg41Partial_false] using heHR) hru hrv hHR1⟩

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): every N<=3 needs
only the pure jets through that same N, rather than the maximal-order pure jets. -/
theorem s1FullGood_upToThree (N : ℕ) (hN : N ≤ 3)
    (hps : ContDiffOn ℝ 3 φ R) (hls : ContDiffOn ℝ 3 l R) (hrs : ContDiffOn ℝ 4 r R)
    (hrn : ∀ p ∈ R, r p ≠ 0)
    (heG : EqOn (partialU R (partialV R φ)) (reg41G R r φ) R)
    (heHL : EqOn (partialU R (partialV R l)) (reg41HL R Λ l φ) R)
    (heHR : EqOn (partialU R (partialV R r)) (reg41HR Λ l r) R)
    (hpu : Reg41AlongGood R R S true N φ) (hpv : Reg41AlongGood R R S false N φ)
    (hlu : Reg41AlongGood R R S true N l) (hlv : Reg41AlongGood R R S false N l)
    (hru : Reg41AlongGood R R S true N r) (hrv : Reg41AlongGood R R S false N r)
    (hri : Reg41LocalExt R S (fun p => (r p)⁻¹)) :
    Reg41FullGood R R S N φ ∧ Reg41FullGood R R S N l ∧ Reg41FullGood R R S N r := by
  have first : ∀ {f : ℝ × ℝ → ℝ}, Reg41AlongGood R R S true 1 f →
      Reg41AlongGood R R S false 1 f → Reg41FullGood R R S 1 f := by
    intro f hu hv
    refine ⟨hu 0 (by omega),fun b => ?_⟩
    cases b
    · exact (reg41AlongGood_succ.1 hv).2 0 (by omega)
    · exact (reg41AlongGood_succ.1 hu).2 0 (by omega)
  interval_cases N
  · exact ⟨hpu 0 (by omega),hlu 0 (by omega),hru 0 (by omega)⟩
  · exact ⟨first hpu hpv,first hlu hlv,first hru hrv⟩
  · exact s1FullGood_orderTwo hd (hps.of_le (by norm_num)) (hls.of_le (by norm_num))
      (hrs.of_le (by norm_num)) hrn heG heHL heHR hpu hpv hlu hlv hru hrv hri
  · exact s1FullGood_orderThree hd hps hls (hrs.of_le (by norm_num))
      hrn heG heHL heHR hpu hpv hlu hlv hru hrv hri

end
/-- Graph node B0-REG41#S1-mixed-to-pure:
the exact order-N continuity implication for every N<=3 on the original Region II. -/
theorem b0Reg41S1_orderN {n : ℕ} (hn : 4 ≤ n) (N : ℕ) (hN : N ≤ 3) {Λ uIn : ℝ} (hΛ : Λ < 0)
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
    (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j φ) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j φ) R)) →
    (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j l) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j l) R)) →
    (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j r) R) ∧
      (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j r) R)) →
    (∃ F, ContinuousOn F S ∧ EqOn F (fun p => (r p)⁻¹) R) →
    (∀ j ≤ N, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w φ) R) ∧
    (∀ j ≤ N, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w l) R) ∧
    (∀ j ≤ N, ∀ w : Fin j → Bool, ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w r) R) := by
  intro R S hp hl hr hri
  obtain ⟨hp', hl', hr'⟩ := s1FullGood_upToThree (s1Region_domain hn hΛ) N hN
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
