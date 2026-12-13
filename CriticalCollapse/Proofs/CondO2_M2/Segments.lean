module

public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section

namespace CriticalCollapse.Cond.O2M2

open Set MeasureTheory B0 Geom O2Chain DoubleNull

-- The conditional O2-A3 proof also uses these characteristic-segment arguments.
-- Their proofs use the strip geometry and solution regularity directly.

theorem sourceStrip {c Λ uIn ε : ℝ} {p : ℝ × ℝ}
    (hε : 0 < ε) (hp : p ∈ RrChainC.firstStrip c Λ uIn ε) :
    p ∈ O2Chain.firstStrip c Λ uIn ε := by
  change (_ ∧ _ ∧ NCData.vCurveEps c Λ ε p.1 ≤ p.2 ∧ _) ∧
    p.2 ≤ Rrx294.epsilonSeam c Λ ε at hp
  exact ⟨hp.1.1, hp.1.2.1.trans_lt (Elem.uEps_neg hε),
    by simpa only [Eps290.vCurveEps_eq_vCurve, NCData.cEps] using hp.1.2.2.1,
    by simpa only [Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, NCData.cEps] using hp.2⟩

/-- Along the upper null edge, every observation has the terminal point of
the matching curve as its incoming endpoint. -/
theorem firstStrip_seam_observation {c Λ uIn ε u : ℝ} (hΛ : Λ < 0) (hε : 0 < ε)
    (hd : 0 < (NCData.cEps c ε) ^ 2) (hu : u ∈ Icc uIn (Elem.uEps ε)) :
    let d := NCData.cEps c ε
    let v := Rrx294.epsilonSeam c Λ ε
    (u, v) ∈ RrChainC.firstStrip c Λ uIn ε ∧ uCurve d Λ v = Elem.uEps ε := by
  intro d v
  have hseam := Elem.uEps_neg hε
  have hv : v = vCurve d Λ (Elem.uEps ε) := by
    simp only [v, Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, d, NCData.cEps]
  have hvneg : v < 0 := by
    rw [hv, Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hseam.ne) _))
  refine ⟨⟨⟨hu.1, hu.2, ?_, hvneg.le⟩, le_rfl⟩,
    hv.symm ▸ Riid288.uCurve_vCurve hd hΛ hseam⟩
  rw [hv, Eps290.vCurveEps_eq_vCurve]
  exact (o2Mj_curveMonotone hd hΛ).monotoneOn (hu.2.trans hseam.le) hseam.le hu.2

theorem segmentInPast {c Λ uIn ε d : ℝ} {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hd : d = NCData.cEps c ε) (hd0 : 0 < d ^ 2) (hΛ : Λ < 0) (hε : 0 < ε)
    (hT : IsBPast (RrChainC.firstStrip c Λ uIn ε) T)
    (hp : p ∈ T) :
    characteristicRegion d Λ p.1 p.2 ⊆ T := by
  have hs := hT.1 hp
  have hs' := sourceStrip hε hs
  have heq : NCData.vCurveEps c Λ ε = vCurve d Λ := by
    rw [Eps290.vCurveEps_eq_vCurve, hd]
  have htop : p.2 ≤ vCurve d Λ (Elem.uEps ε) := by
    simpa only [Rrx294.epsilonSeam, heq] using hs.2
  have heps0 : Elem.uEps ε < 0 := Elem.uEps_neg hε
  have hvt : vCurve d Λ (Elem.uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hd0]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr heps0.ne) _))
  have hv := htop.trans_lt hvt
  have hb0 : uCurve d Λ p.2 < 0 := by
    rw [Riid288.uCurve_eq hd0 hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos d hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hb : uCurve d Λ p.2 ≤ Elem.uEps ε :=
    (o2Mj_curveMonotone hd0 hΛ).le_iff_le hb0.le heps0.le |>.mp (by
      rwa [Riid288.vCurve_uCurve hd0 hΛ hv])
  intro w hw
  apply hT.2 p hp w ?_ ⟨hw.1, hw.2.2.2⟩
  change (_ ∧ _ ∧ NCData.vCurveEps c Λ ε w.1 ≤ w.2 ∧ _) ∧
    w.2 ≤ Rrx294.epsilonSeam c Λ ε
  exact ⟨⟨hs'.1.trans hw.1, hw.2.1.trans hb, by rw [heq]; exact hw.2.2.1,
    (hw.2.2.2.trans_lt hv).le⟩, hw.2.2.2.trans hs.2⟩

theorem segmentContinuity {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {d c Λ u v : ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hd : 0 < d ^ 2) (hΛ : Λ < 0) (hu : u < 0) (hv : v < 0)
    (hstart : vCurve d Λ u ≤ v) (hsub : characteristicRegion d Λ u v ⊆ D)
    (hV : ∀ p ∈ characteristicRegion d Λ u v, 0 < partialV D r p) :
    let b := uCurve d Λ v
    let g := fun s => Model2.renormLapse D Ω r (s, vCurve d Λ s)
    let J := fun s => printedJ D Ω r φ c d Λ s v
    let Q := fun s => ∫ t in s..b, |Λ| / 4 * |t| * g t
    ContinuousOn g (Icc u b) ∧ ContinuousOn J (Icc u b) ∧ ContinuousOn Q (Icc u b) := by
  intro b g J Q
  have hb0 : b < 0 := by
    dsimp only [b]
    rw [Riid288.uCurve_eq hd hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos d hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hab : u ≤ b := (o2Mj_curveOrder hd hΛ hu hv).mp hstart
  have hcurve : Continuous (vCurve d Λ) := by
    rw [funext (Riid288.vCurve_eq (Λ := Λ) hd)]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  have hcurveMap (s : ℝ) (hs : s ∈ Icc u b) :
      (s, vCurve d Λ s) ∈ characteristicRegion d Λ u v :=
    ⟨hs.1, hs.2, le_rfl, (o2Mj_curveOrder hd hΛ (hs.2.trans_lt hb0) hv).mpr hs.2⟩
  have hgc : ContinuousOn g (Icc u b) := by
    have hγ : ContinuousOn (Model2.renormLapse D Ω r) (characteristicRegion d Λ u v) :=
      (hSol.2.2.1.continuousOn.mono hsub).div
        ((contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by norm_num))
          hSol.2.1).continuousOn.mono hsub) (fun p hp => (hV p hp).ne')
    exact hγ.comp (continuousOn_id.prodMk hcurve.continuousOn) hcurveMap
  obtain ⟨hJ1, hJ2, hJ3⟩ :=
    o2Mj_printedIntegrable (cSharp := c) hSol hd hΛ hu hv hstart hsub
      (fun p hp => (hV p hp).ne')
  have hi := (hJ1.add hJ2).add hJ3
  have hQ := ((continuousOn_id.abs.const_mul (|Λ| / 4)).mul hgc).intervalIntegrable_of_Icc
    (μ := volume) hab
  have primitive {f : ℝ → ℝ} (hf : IntervalIntegrable f volume u b) :
      ContinuousOn (fun s => ∫ t in s..b, f t) (Icc u b) := by
    have hb' : b ∈ uIcc u b := by rw [uIcc_of_le hab]; exact ⟨hab, le_rfl⟩
    have hcont := (intervalIntegral.continuousOn_primitive_interval' hf hb').neg
    rw [uIcc_of_le hab] at hcont
    refine hcont.congr (fun s _ => ?_)
    change (∫ t in s..b, f t) = -(∫ t in b..s, f t)
    exact intervalIntegral.integral_symm _ _
  exact ⟨hgc, primitive hi, primitive hQ⟩

theorem reflectIntegral {u b : ℝ} (hu : u < 0) (hb : b < 0)
    (f : ℝ → ℝ) :
    (∫ s in u..b, f s) = ∫ s in |b|..|u|, f (-s) := by
  rw [abs_of_neg hu, abs_of_neg hb, intervalIntegral.integral_comp_neg, neg_neg, neg_neg]

end CriticalCollapse.Cond.O2M2
