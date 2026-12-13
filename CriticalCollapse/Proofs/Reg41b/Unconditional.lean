module

public import CriticalCollapse.Proofs.Reg41b.HigherStep
public import CriticalCollapse.Proofs.Reg41b.FullSources
public import CriticalCollapse.Proofs.Reg41b.FullBridge

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41, first conclusion:
from precisely (Q0), (Q1'), every ordered coordinate word of phi and log lapse through
order three, and of radius through order four, extends continuously to Region II union the cone. -/
theorem b0Reg41_wordExtensions {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3 φ ∧
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3
      (fun p => Real.log (Ω2 p)) ∧
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 4 r := by
  let R := toUV n '' regionII n Λ uIn
  let A := reg41Above n Λ uIn
  let S := reg41Strip n Λ uIn
  let l := fun p => Real.log (Ω2 p)
  have hd := reg41_localDomain (by omega) hΛ h
  obtain ⟨hrs, hps, hls⟩ := reg41_localSmooth_inputs (by omega) hΛ h
  obtain ⟨hrsg, hpsg, hlsg⟩ := reg41_smooth_inputs h
  obtain ⟨hpu, hlu, hru, hpvu, hrvu⟩ := b0Reg41S2_pureU_local hn hΛ h
  obtain ⟨hpv, hlv, hrv⟩ := reg41_pureV_local hn hΛ h
  obtain ⟨heG, heHL, heHR, _⟩ := reg41_local_equations (by omega) hΛ h
  have heHL' : EqOn (partialU R (partialV R l)) (reg41HL R Λ l φ) A :=
    (reg41Local_comm hd hls).symm.trans heHL
  have hrn : ∀ p ∈ A, r p ≠ 0 := fun _ hp =>
    (reg41_radius_pos_strict h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).ne'
  obtain ⟨hri0, _, _⟩ := reg41_local_radius_algebra hn hΛ h
  have hri0g : Reg41AlongGood R A S true 0 (fun p => (r p)⁻¹) := reg41_alongGood_zero hri0
  have hruu := (reg41AlongGood_succ.1 hru).2
  have hpuu := (reg41AlongGood_succ.1 hpu).2
  simp only [reg41Partial_true] at hruu hpuu
  have hG0 := reg41AlongGood_G hd true 0 hrs hps hrn hri0g
    (reg41AlongGood_mono (by omega) hruu) (reg41AlongGood_mono (by omega) hrvu)
    (reg41AlongGood_mono (by omega) hpuu) (reg41AlongGood_mono (by omega) hpvu)
  have hHL0 := reg41AlongGood_HL hd true 0 Λ hls hps
    (reg41AlongGood_mono (by omega) hlu) (reg41AlongGood_mono (by omega) hpuu)
    (reg41AlongGood_mono (by omega) hpvu)
  have hHR0 := reg41AlongGood_HR hd true 0 Λ hls hrs
    (reg41AlongGood_mono (by omega) hlu) (reg41AlongGood_mono (by omega) hru)
  have hp2 : Reg41FullGood R A S 2 φ :=
    reg41FullGood_of_pure hd 0 hps (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heG)
      (reg41AlongGood_mono (by omega) hpu) (reg41AlongGood_mono (by omega) hpv) (hG0 0 le_rfl)
  have hl2 : Reg41FullGood R A S 2 l :=
    reg41FullGood_of_pure hd 0 hls (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heHL')
      (reg41AlongGood_mono (by omega) hlu) (reg41AlongGood_mono (by omega) hlv) (hHL0 0 le_rfl)
  have hr2 : Reg41FullGood R A S 2 r :=
    reg41FullGood_of_pure hd 0 hrs (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heHR)
      (reg41AlongGood_mono (by omega) hru) (reg41AlongGood_mono (by omega) hrv) (hHR0 0 le_rfl)
  have hri1 := reg41FullGood_inv hd 1 hrs hrn hri0 (reg41FullGood_mono (by omega) hr2)
  have hru1 : Reg41FullGood R A S 1 (partialU R r) := by
    simpa only [reg41Partial_true] using hr2.2 true
  have hrv1 : Reg41FullGood R A S 1 (partialV R r) := by
    simpa only [reg41Partial_false] using hr2.2 false
  have hpu1 : Reg41FullGood R A S 1 (partialU R φ) := by
    simpa only [reg41Partial_true] using hp2.2 true
  have hpv1 : Reg41FullGood R A S 1 (partialV R φ) := by
    simpa only [reg41Partial_false] using hp2.2 false
  have hG1 := reg41FullGood_G hd 1 hrs hps hrn hri1 hru1 hrv1 hpu1 hpv1
  have hHL1 := reg41FullGood_HL hd 1 Λ hls hps (reg41FullGood_mono (by omega) hl2) hpu1 hpv1
  have hHR2 := reg41FullGood_HR hd 2 Λ hls hrs hl2 hr2
  have hp3 : Reg41FullGood R A S 3 φ :=
    reg41FullGood_of_pure hd 1 hps (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heG)
      hpu hpv hG1
  have hl3 : Reg41FullGood R A S 3 l :=
    reg41FullGood_of_pure hd 1 hls (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heHL')
      hlu hlv hHL1
  have hr4 : Reg41FullGood R A S 4 r :=
    reg41FullGood_of_pure hd 2 hrs (by simpa only [reg41Partial_true, reg41Partial_false, reg41Along] using heHR)
      hru hrv hHR2
  exact ⟨reg41_wordExtensions_of_full (by omega) hΛ h hpsg hp3,
    reg41_wordExtensions_of_full (by omega) hΛ h hlsg hl3,
    reg41_wordExtensions_of_full (by omega) hΛ h hrsg hr4⟩

/-- Graph node B0-REG41, unconditional conclusion:
phi and log lapse extend with one-sided C3 regularity, radius with C4 regularity, and the
positive lapse with C3 regularity, on every prescribed closed rectangle up to the cone. -/
theorem b0Reg41 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ uIn) ∧ EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      (∀ p ∈ coneC0minus uIn, 0 < Ω2' p) ∧
      ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
        ContDiffOn ℝ 3 φ' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc uIn u1 ×ˢ Icc V1 0) := by
  obtain ⟨hp, hl, hr⟩ := b0Reg41_wordExtensions hn hΛ h
  exact b0Reg41_of_wordExtensions hn hΛ h hp hl hr

end CriticalCollapse.B0
