module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLogLower
public import CriticalCollapse.Proofs.RrChainA.AnomalyRadiusIntegral

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull NCData Rrx294

/-- Graph node RR-F1-H, H-low and R63B-4, A0
( L37–42; RR-63B-STEPS L225–228): throughout
the actual background region the second outgoing radius derivative is
nonnegative. This global sign, including Gamma, allows the absolute first
anomaly integral to be identified with its signed primitive. -/
theorem rrF1H_backgroundRadiusNonneg {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn,
        0 ≤ partialV (regionK (c^2) (curveCoeffEps c Λ 0) uIn)
          (partialV (regionK (c^2) (curveCoeffEps c Λ 0) uIn) r) p := by
  obtain ⟨UL,hUL,hUL1,HL⟩ := rrF1H_backgroundLogLower hn hΛ
  obtain ⟨C0,hC0,B,hB,U0,hU0,_hU01,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨CI,hCI,UI,hUI,_hUI1,HI⟩ := rr63aU_inputs7 hn hΛ
  let U := min UL (min U0 UI)
  refine ⟨U,lt_min hUL (lt_min hU0 hUI),(min_le_left _ _).trans hUL1,?_⟩
  intro c uIn hc huIn hcut Ω r φ hs hd p hp
  let K := curveCoeffEps c Λ 0
  let D := regionK (c^2) K uIn
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hpar : (c^2,K) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have hcutI : |uIn| ≤ UI := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have H := HB c K uIn hpar huIn
    (hcut.trans ((min_le_right _ _).trans (min_le_left _ _))) Ω r φ hs hd
  have Hlog := HL c uIn hc huIn (hcut.trans (min_le_left _ _)) Ω r φ hs hd
  have hP1 := riaBc_threshold_p1 hΛ
    (show 3/4 ≤ c^2 by linarith only [(rrP_sourceParameterBounds hn hc).1])
    (rrP_sourceParameterBounds hn hc).2 hK huIn
    (hcutI.trans (HI c K uIn hpar huIn hcutI).1)
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hi := intervalIntegral.integral_nonneg (μ := volume) hp.2.2.1
    (f := fun s => r (s,p.2)*partialV D Ω (s,p.2)+Ω (s,p.2)*partialV D r (s,p.2))
    (fun s ht => by
      have hq : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
      have hr0 := (hd.1 _ hq).1
      have hΩ0 := (hs.2.2.2.2.2.1 _ hq).le
      have hrv0 : 0 ≤ partialV D r (s,p.2) := by
        have hh := ((H.2.2.1.1 _ hq).1).1
        linarith only [hh]
      have hl0 : 0 ≤ partialV D (fun q => Real.log (Ω q)) (s,p.2) :=
        (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (Hlog _ hq)
      have he : partialV D (fun q => Real.log (Ω q)) (s,p.2) =
          partialV D Ω (s,p.2)/Ω (s,p.2) := by
        simpa only [div_eq_mul_inv,mul_comm] using
          (GT03.partialV_log (hs.2.1 _ hq)
            (hs.2.2.1.differentiableOn (by norm_num) _ hq) (hs.2.2.2.2.2.1 _ hq).ne')
      have hdΩ : 0 ≤ partialV D Ω (s,p.2) := by
        rw [he] at hl0
        have hh := mul_nonneg hl0 hΩ0
        rwa [div_mul_cancel₀ _ (hs.2.2.2.2.2.1 _ hq).ne'] at hh
      exact add_nonneg (mul_nonneg hr0 hdΩ) (mul_nonneg hΩ0 hrv0))
  have hrad := rrF1H_radiusSecondIntegral hΛ hK huIn hP1 hs hd hp
  rw [hrad]
  exact mul_nonneg (by positivity) hi

end CriticalCollapse.RrChainA
