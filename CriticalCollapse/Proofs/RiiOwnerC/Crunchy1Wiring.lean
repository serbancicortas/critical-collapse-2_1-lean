module

public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.ActualChart
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.C0Contracts
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.LapseSecondTrace
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.LapseSecondTraceExtension
public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.ScalarTraceLimit
public import CriticalCollapse.Proofs.RiiOwnerC.LapseMixedSource
public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondIntegralSource
public import CriticalCollapse.Proofs.RiiOwnerC.RadiusThirdNode
public import CriticalCollapse.Proofs.RiiOwnerB.LapseUClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.LapseVClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set Filter Topology MeasureTheory

/-- The landed V-lapse estimate, with all its clauses in the order used by
the conditional proofs. The Region I lapse is the same actual source field. -/
private theorem lapseV_contract_from_landed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          let uC := uCurve c Λ (-|p.2| ^ (2 * n))
          partialV (regionIIV n c Λ uIn) l p = partialV (regionIIV n c Λ uIn) l (uC, p.2) +
            ∫ t in uC..p.1, (Λ / 2) * O (t, p.2) - partialU (regionIIV n c Λ uIn) Φ (t, p.2) * partialV (regionIIV n c Λ uIn) Φ (t, p.2) ∧
          |partialV (regionIIV n c Λ uIn) l p| + |partialV (regionIIV n c Λ uIn) l (uC, p.2)| ≤
            C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (n - 1) * |uC| ^ (-1 / 2 : ℝ))) ∧
        (∀ p ∈ regionI c Λ uIn,
          Real.log ((2 * (n : ℝ)) * |p.2| ^ (c ^ 2) * Ω2 p) =
            4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
              (Real.log (Ω2 p) - Real.log (GarfExact.lapse c p)) +
              Real.log (2 * (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) ∧
          |partialV (regionI c Λ uIn)
              (fun q => Real.log ((2 * (n : ℝ)) * |q.2| ^ (c ^ 2) * Ω2 q)) p| ≤
            C * |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialV ((regionIIV n c Λ uIn)) (fun p => Real.log (O p)))
            ((regionIIV n c Λ uIn)) := by
  obtain ⟨U, hU, C, hC, H⟩ := RiiOwnerB.lapseFirstDerivativeV_of_centerData n hn Λ hΛ A hA
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve O Φ
  have hLapse := H c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC, ?_, ?_, hLapse.2.2.2⟩
  · intro p hp
    refine ⟨hLapse.1 p hp, ?_⟩
    simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, neg_div]
      using hLapse.2.2.1 p hp
  · intro p hp
    have hcB := Phia285.canonicalParameter_bounds hn hc
    have hp0 : p ∈ GarfExact.D0 :=
      ⟨hp.2.2.1, hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
    have hRegionI := hLapse.2.1 p hp
    rw [GarfProv.lapse_eq c hp0] at hRegionI
    simpa only [neg_div] using hRegionI

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1806–1823): the mixed, matching-curve and pure V estimates and
both continuous extensions on the actual centre-data solution. -/
theorem mainPropositionRegionII_lapseSecondDerivatives_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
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
  obtain ⟨A, hA, UD, hUD, HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U0, hU0, C0, _, H0⟩ := Closure2.c0Contracts_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uv, hUv, Cv, _, Hv⟩ := lapseV_contract_from_landed n hn Λ hΛ A hA
  obtain ⟨U1, hU1, C1, hC1, H1⟩ := RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  obtain ⟨U2, hU2, C2, hC2, H2⟩ := RiiOwnerB.dV2Phi_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ud, hUd, Cd, _, Hd⟩ := RiiOwnerB.riiDuphi_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ug, hUg, Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  let q := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp ^ 2 = q := Real.sq_sqrt hq
  have hm : (-cp) ^ 2 = q := by simpa only [neg_sq] using hp
  obtain ⟨UP, hUP, TP, hTP, HP⟩ := Closure2.lapseSecond_trace_fixedC n hn Λ hΛ A hA cp hp
  obtain ⟨UN, hUN, TN, hTN, HN⟩ := Closure2.lapseSecond_trace_fixedC n hn Λ hΛ A hA (-cp) hm
  let T := max TP TN
  have hT : 0 < T := hTP.trans_le (le_max_left _ _)
  let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  let Bm := 1 + |C0| + |1 + Cd| + |C1|
  let CM := |Λ| / 2 * Bm + Bm ^ 2
  let Bi := 1 + |Λ / 2| + |C0| + |Cv| + |1 + Cd| + |C1| + |C2 * (C0⁻¹) ^ (-1 / 2 : ℝ)|
  let CI := 3 * Bi ^ 3 * 48 * (1 + K) ^ (2 * (n : ℝ))
  let C := CM + T + CI
  have hCM : 0 < CM := by dsimp [CM, Bm]; positivity
  have hCI : 0 < CI := by dsimp [CI, Bi]; positivity
  let cutoffs : List ℝ := [1, UD, U0, Uv, U1, U2, Ud, Ug, UP, UN]
  obtain ⟨U, hU, HU⟩ := RiiOwnerA.common_positive_cutoff cutoffs (by
    intro x hx
    simp only [cutoffs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData O
  have within (x : ℝ) (hx : x ∈ cutoffs) : uIn ∈ Ico (-x) 0 :=
    ⟨by linarith [huIn.1, HU x hx], huIn.2⟩
  let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
  let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
  let P := regionIIV n c Λ uIn
  have hCurve := HD c hc uIn (within UD (by simp [cutoffs])) Ω2 r φ hSol hData
  have hC0 := H0 c hc uIn (within U0 (by simp [cutoffs])) Ω2 r φ hSol hData hCurve
  have hLapseV := Hv c hc uIn (within Uv (by simp [cutoffs])) Ω2 r φ hSol hData hCurve
  have hFirst := H1 c hc uIn (within U1 (by simp [cutoffs])) Ω2 r φ hSol hData hCurve
  have hSecond := H2 c hc uIn (within U2 (by simp [cutoffs])) Ω2 r φ hSol hData hCurve
  have hDuPhi := Hd c hc uIn (within Ud (by simp [cutoffs])) Ω2 r φ hSol hData hCurve
  have hChart := Hg c hc uIn (within Ug (by simp [cutoffs])) Ω2 r φ hSol hData
  have hOne := within 1 (by simp [cutoffs])
  have hTrace : ∀ p ∈ P,
      |partialV P (partialV P (fun q => Real.log (O q)))
        (uCurve c Λ (-|p.2| ^ (2 * n)), p.2)| ≤
      T * |p.2| ^ ((n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) := by
    have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
    rcases hs with rfl | rfl
    · intro p hpP
      exact (HP uIn (within UP (by simp [cutoffs])) Ω2 r φ hSol hData hCurve p hpP).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (by positivity))
    · intro p hpP
      exact (HN uIn (within UN (by simp [cutoffs])) Ω2 r φ hSol hData hCurve p hpP).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (by positivity))
  obtain ⟨F, G, hF, eF, hG, eG⟩ := hFirst.2.2
  obtain ⟨Z, hZ, eZ, zZ⟩ := hSecond.2.2.1
  obtain ⟨S, M, hS, eS, hM, eM⟩ := hSecond.2.2.2.2
  have hTraceLimit := Closure2.trace_limit_of_zero_extension hn hc hΛ huIn.2
    (f := fun V => partialV P (fun z => Real.sqrt (R z) * partialV P Φ z)
      (uCurve c Λ (-|V| ^ (2 * n)), V)) hZ (fun _ hpP => eZ hpP) zZ
  obtain ⟨_, hMixed, L, hL, eL⟩ := lapseSecond_mixed_of_sourceInputs
    n hn Λ hΛ C0 C1 Cd c hc uIn hOne O R Φ hChart.1 hC0.1 hC0.2
      ⟨hC1, fun p hpP => ⟨hFirst.1 p hpP, by simpa only [neg_div] using hFirst.2.1 p hpP⟩,
        F, G, hF, hG, eF, eG⟩ hDuPhi
  obtain ⟨_, hIntegral, I, hI, eI, hFormula⟩ := lapseSecond_integral_of_sourceInputs
    n hn Λ hΛ C0 Cv C1 C2 Cd c hc uIn hOne O R Φ Ω2 hChart.1 hChart.2 hC0.1 hC0.2 hLapseV
      ⟨hC1, fun p hpP => ⟨hFirst.1 p hpP, by simpa only [neg_div] using hFirst.2.1 p hpP⟩,
        F, G, hF, hG, eF, eG⟩
      ⟨hC2, fun p hpP => ⟨hSecond.1 p hpP, hSecond.2.1 p hpP,
          by simpa only [neg_div] using hSecond.2.2.2.1 p hpP⟩,
        hTraceLimit, S, M, hS, hM, eS, eM⟩ hDuPhi
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨z, hz, rfl⟩
    exact ⟨z, Or.inr hz, rfl⟩
  have hChart3 := Model2.isDoubleNullSolution_mono
    (solution_all_orders hChart.1 hChart.2 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  obtain ⟨T0, hT0, eT0, _⟩ := Closure2.lapseSecond_trace_extension hn hc hΛ hOne hT.le hChart3 hTrace
  have hMixedC : CM ≤ C := by dsimp [C]; linarith
  have hTraceC : T ≤ C := by dsimp [C]; linarith
  have hSumC : T + CI ≤ C := by dsimp [C]; linarith
  refine ⟨hC, ?_, L, fun p => T0 p + I p, hL, hT0.add hI, eL, ?_⟩
  · intro p hpP
    refine ⟨(hMixed p hpP).trans (mul_le_mul_of_nonneg_right hMixedC (by positivity)),
      (hTrace p hpP).trans ?_, ?_⟩
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hTraceC
        (show 0 ≤ |p.2| ^ ((n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) by positivity)
    · rw [hFormula p hpP]
      have hIntegralAt : |I p| ≤ CI * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ)) := by
        rw [eI hpP]
        exact hIntegral p hpP
      apply ((abs_add_le _ _).trans (add_le_add (hTrace p hpP) hIntegralAt)).trans
      have hnon : 0 ≤ |p.1| ^ (2 * c ^ 2 + 2) := by positivity
      have H := mul_le_mul_of_nonneg_right hSumC
        (show 0 ≤ |p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) by positivity)
      nlinarith only [H, mul_nonneg hT.le hnon]
  · intro p hpP
    dsimp only
    rw [eT0 hpP]
    exact (hFormula p hpP).symm

/-- Graph node RII-R3 (RII-MAIN-GAPS §7.3, arXiv v1 L.1826–1827):
both mixed third-radius estimates and both continuous extensions, with
one coefficient uniform in the canonical sign and actual solution. -/
theorem riiR3_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialU P (partialU P (partialV P R)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |partialU P (partialV P (partialV P R)) p| ≤
          C * (|p.1| ^ (2*c^2+2) + |p.2| ^ (n-1) *
            |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2:ℝ) * |p.1| ^ (c^2+1))) ∧
      ∃ F G : ℝ × ℝ → ℝ,
        ContinuousOn F (P ∪ coneC0Minus uIn) ∧ ContinuousOn G (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialU P (partialU P (partialV P R))) P ∧
        EqOn G (partialU P (partialV P (partialV P R))) P := by
  obtain ⟨A, hA, UD, hUD, HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U0, hU0, C0, _, H0⟩ := Closure2.c0Contracts_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uu, hUu, Cu, hCu, Hu⟩ := RiiOwnerB.lapseFirstDerivativeU_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uv, hUv, Cv, _, Hv⟩ := lapseV_contract_from_landed n hn Λ hΛ A hA
  obtain ⟨Ug, hUg, Hg⟩ := Closure2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨C, hC, HC⟩ := riiR3_of_inputs n hn Λ hΛ C0 Cu Cv
  let cutoffs : List ℝ := [1, UD, U0, Uu, Uv, Ug]
  obtain ⟨U, hU, HU⟩ := RiiOwnerA.common_positive_cutoff cutoffs (by
    intro x hx
    simp only [cutoffs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData P R
  have within (x : ℝ) (hx : x ∈ cutoffs) : uIn ∈ Ico (-x) 0 :=
    ⟨by linarith [huIn.1, HU x hx], huIn.2⟩
  have hCurve := HD c hc uIn (within UD (by simp [cutoffs])) Ω r φ hSol hData
  have hC0 := H0 c hc uIn (within U0 (by simp [cutoffs])) Ω r φ hSol hData hCurve
  have hLapseU := Hu c hc uIn (within Uu (by simp [cutoffs])) Ω r φ hSol hData hCurve
  have hLapseV := Hv c hc uIn (within Uv (by simp [cutoffs])) Ω r φ hSol hData hCurve
  have hChart := Hg c hc uIn (within Ug (by simp [cutoffs])) Ω r φ hSol hData
  exact HC c hc uIn (within 1 (by simp [cutoffs])) _ R _ Ω hChart.1 hChart.2 hC0.1 hC0.2
    ⟨hCu, fun p hp => ⟨hLapseU.1 p hp, hLapseU.2.1 p hp⟩, hLapseU.2.2⟩ hLapseV

end CriticalCollapse.RiiOwnerC
