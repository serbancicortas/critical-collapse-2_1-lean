module

public import CriticalCollapse.Proofs.C3Fwd.RegionIIForSourceRows
public import CriticalCollapse.Proofs.C3Fwd.RegionIITraceOnCone
public import CriticalCollapse.Proofs.C3Fwd.ExteriorForSourceRows
public import CriticalCollapse.Proofs.C3Fwd.AreaOnSourceCone
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem CextO MeasureTheory
open scoped ENNReal

/-- Graph node H4-AREA (H4-CHECK L250–273): assemble the two fourth
traces and the full area-radius conclusion on one landed B0-BG family.
The small cone cutoff precedes the background and the choice of epsilon. -/
theorem h4Area_on_landed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      ∀ ε : ℝ, 0 < ε → uEps ε ∈ Ico uIn 0 →
        let R := forwardRadius r V0 ε
        let d := forwardDatum n r φ V0 ε
        let J := Icc 0 R
        0 < R ∧
        MemIntervalW4p 2 R d ∧
        (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun ρ => (1+ρ^2)^j*(iteratedDerivWithin j d J ρ)^2*ρ) J) ∧
        (ContDiffOn ℝ 3 d J ∧ ∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
          |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
        (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
          |iteratedDerivWithin 4 (fun W => φ (uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
            C*(1+|V|^(-(9/23:ℝ)))) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (r (uEps ε,0))) ∧
        (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
          (ENNReal.ofReal p) (volume.restrict J)) := by
  obtain ⟨UB,Vstar,κ,CE,CI,hUB,hVstar,_,_,hCI,hBg⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  obtain ⟨UI,E,hUI,hE,hIntegral⟩ := h4Area_regionIIIntegral_for_source_rows n hn Λ hΛ CI hCI
  obtain ⟨A,hA,hJet⟩ := h4Area_matchingCurveJet n hn Λ hΛ
  let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (b0c n) hc.1 hc.2).2.2.2.2.1
  let P := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hP : 0 < P := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  let U := min UB (min UI (min UF (min 1 (P/2))))
  have hU : 0 < U := lt_min hUB (lt_min hUI (lt_min hUF (lt_min zero_lt_one (half_pos hP))))
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 huAbs huIn hV0 hVmax
  obtain ⟨Ω,r,φ,hSol,_,hExt,hPos,_,_,hEst⟩ :=
    hBg uIn V0 (huAbs.trans (min_le_left _ _)) huIn hV0 hVmax
  have huI : |uIn| ≤ UI := huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huF : uIn ∈ Ico (-UF) 0 := by
    have h := huAbs.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith only [h],huIn⟩
  have hu1 : |uIn| ≤ 1 := huAbs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have huP : |uIn| ≤ P/2 := huAbs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hShape := (b0Par_P1 n hn hΛ huIn).2 (huP.trans_lt (by linarith only [hP]))
  let D := toUV n '' B0.regionII n Λ uIn
  obtain ⟨hsol5,hDpos,hInit⟩ := hJet uIn huF V0 hV0 Ω r φ hSol
  have hsol4 := Trans.isDoubleNullSolution_of_le hsol5 (by norm_num : 2 ≤ 4) (by norm_num)
  have hInt := hIntegral uIn huI huIn Ω r φ hsol4 hDpos hEst.2.1.1
    (fun q hq => ⟨(hEst.2.1.2.1 q hq).1,(hEst.2.1.2.1 q hq).2.1⟩)
  have hRight := h4Area_exteriorFourth_for_source_rows hn huIn hV0 hSol.1
    (fun p hp => ⟨(hPos.2 p hp).1,(hPos.2 p hp).2.1⟩) hEst.2.2
  refine ⟨Ω,r,φ,hSol.1,?_⟩
  intro ε hε hu
  let u := uEps ε
  have hn1 : 1 ≤ n := by omega
  have huU : |u| ≤ 1 := by
    have h := hu1
    rw [abs_of_neg huIn] at h
    rw [abs_of_neg hu.2]
    linarith only [hu.1,h]
  have hUFu : -UF ≤ u := huF.1.trans hu.1
  have hr0 : 0 < r (u,0) :=
    (hPos.2 (u,0) ⟨hu.1,hu.2,le_rfl,hV0.le⟩).2.2.trans_le
      (hPos.2 (u,0) ⟨hu.1,hu.2,le_rfl,hV0.le⟩).2.1
  have hLeft := h4Area_regionIIFourth_on_cone hn hΛ hV0 hu huU (hShape u hu)
    hUF hUFu hA.le hE.le hSol.1 hsol5 hDpos hr0 hInit
    (fun V hV => hInt (u,V) ((reg41_region_iff hn1 hΛ).2 ⟨hu.1,hu.2,hV.1,hV.2⟩))
  have hR : 0 < forwardRadius r V0 ε :=
    hr0.trans_le (hPos.2 (u,V0) ⟨hu.1,hu.2,hV0.le,le_rfl⟩).1
  exact ⟨hR,h4Area_transfer_on_source_cone hn hΛ huIn hV0 hε hu (hShape u hu)
    hSol hExt hLeft (hRight u hu)⟩

end CriticalCollapse.C3Fwd
