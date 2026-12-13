module

public import CriticalCollapse.Proofs.Prio14.StandingBackground
public import CriticalCollapse.Proofs.MiscBGB.SecondStripBackgroundFull
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.Prio14.SourceStripRanges

@[expose] public section

namespace CriticalCollapse.Prio14
open Set B0 Elem NCData MiscBGB Rrx294

/-- Graph node S2-K20 (BDFAM-CLOSE §2.6), background half.
The standing physical solution and any of its closed power-chart
representatives satisfy the same sharp bounds on the whole chart strip.
The coefficient precedes the cone, the background fields and epsilon. -/
theorem s2_background_slopes_on_standing_strip {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.b0D uIn
      let Dc := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧
        B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
      ∀ {O r phi Ob rb phib : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 2 Λ D O r phi →
      HasCenterData D (phiCenterLog (b0c n)) O r phi →
      IsDoubleNullSolution 3 Λ Dc Ob rb phib →
      (∀ p ∈ D, Ob (B0.toUV n p) =
        (2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) * O p ∧
        rb (B0.toUV n p) = r p ∧ phib (B0.toUV n p) = phi p) →
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 16 →
        let S := strip2 uIn (uEps eps)
          (coordV n (vCurveEps (b0c n) Λ eps (uEps eps)))
        S ⊆ Dc ∧ ∀ p ∈ S,
          (∀ q : KFamily,
            |partialV Dc (q.value Dc Ob rb phib) p| ≤ C * |p.1| ^ (-12 : ℝ) ∧
            |partialV Dc (q.value Dc Ob rb phib) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
            |partialV Dc (q.value Dc Ob rb phib) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV Dc (KFamily.value .radialNull Dc Ob rb phib) p| ≤ C * |p.1| ^ (-8 : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨U, hU, hU1, hUB, C, hC, H⟩ := bgCommon_secondStrip_slopes hn hΛ
  obtain ⟨T, hT, _, HT⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hΛ
  refine ⟨min U T, lt_min hU hT, (min_le_left _ _).trans hU1, C, hC, ?_⟩
  intro uIn hu D Dc O r phi Ob rb phib hSol hCenter hClosed hChart
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U T)).trans hu.1, hu.2⟩
  have huB : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUB).trans huU.1, hu.2⟩
  have huT : |uIn| ≤ T := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1, min_le_right U T]
  obtain ⟨O', r', phi', hSol', hO', hr', hphi', hSlope⟩ := H uIn huU
  have hAgree := s2_background_chart_agrees_with_centre_data hn hΛ
    (b0Par_c_pos n hn) (b0Par_c_sq n hn) huB hSol hCenter
  have hFields (p : ℝ × ℝ) (hp : p ∈ B0.toUV n '' D) :
      O' p = Ob p ∧ r' p = rb p ∧ phi' p = phib p := by
    obtain ⟨z, hz, rfl⟩ := hp
    have hp : B0.toUV n z ∈ B0.toUV n '' D := ⟨z, hz, rfl⟩
    have h1 := hAgree z hz
    have h2 := hChart z hz
    exact ⟨(hO' hp).trans (h1.1.trans h2.1.symm),
      (hr' hp).trans (h1.2.1.trans h2.2.1.symm),
      (hphi' hp).trans (h1.2.2.trans h2.2.2.symm)⟩
  have hDeriv := s2_closed_background_slopes_agree hn1
    hSol'.2.2.1.continuousOn hSol'.2.2.2.1.continuousOn hSol'.2.2.2.2.1.continuousOn
    hClosed.2.2.1.continuousOn hClosed.2.2.2.1.continuousOn hClosed.2.2.2.2.1.continuousOn
    (fun p hp => (hFields p hp).1) (fun p hp => (hFields p hp).2.1)
    (fun p hp => (hFields p hp).2.2)
  intro eps he he16 S
  let vE := vCurveEps (b0c n) Λ eps (uEps eps)
  have huE := uEps_neg he
  have hvE : vE < 0 := vCurveEps_neg _ _ _ _ hΛ
    (mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne') huE
  have hPhysical (p : ℝ × ℝ) (hp : p ∈ S) :
      ∃ v ∈ Icc vE 0, B0.toUV n (p.1, v) = p ∧ (p.1, v) ∈
        {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 < 0 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 0} := by
    change p ∈ strip2 uIn (uEps eps) (coordV n vE) at hp
    rw [strip2_eq_prod] at hp
    let v := -|p.2| ^ (2 * n)
    have hv0 : v ≤ 0 := neg_nonpos.mpr (by positivity)
    have hav := abs_le_abs_of_nonpos hp.2.2 hp.2.1
    have hv : vE ≤ v := calc
      vE = -|coordV n vE| ^ (2 * n) := (SmallB151.negPow_coordV hn1 hvE.le).symm
      _ ≤ v := neg_le_neg (pow_le_pow_left₀ (abs_nonneg p.2) hav _)
    have huv : p.1 ≤ v := by
      have hcut := HT eps uIn (uEps eps) he he16 huT ⟨hp.1.1.trans hp.1.2, le_rfl⟩
      change |vE| ≤ |uEps eps| / 6 at hcut
      rw [abs_of_neg hvE, abs_of_neg huE] at hcut
      linarith only [hcut, huE, hp.1.2, hv]
    exact ⟨v, ⟨hv, hv0⟩, Prod.ext rfl (SmallB151.coordV_negPow hn1 hp.2.2),
      hp.1.1, hp.1.2.trans_lt huE, huv, hv0⟩
  have hSub : S ⊆ Dc := by
    intro p hp
    obtain ⟨v, hv, hEq, hMem⟩ := hPhysical p hp
    have hpLow : B0.b0Vchart n p.1 ≤ B0.b0Vchart n v := by
      rcases hv.2.lt_or_eq with hneg | hzero
      · exact (B0.b0Vchart_le_iff hn1 hMem.2.1 hneg).2 hMem.2.2.1
      · have hz : B0.b0Vchart n (0 : ℝ) = 0 := by
          simp only [B0.b0Vchart, abs_zero, Real.zero_rpow (B0.chartExp_pos hn1).ne', neg_zero]
        rw [hzero, hz]
        exact (B0.b0Vchart_neg hMem.2.1).le
    change (p.1, B0.b0Vchart n v) = p at hEq
    have hpEq := congrArg Prod.snd hEq
    change p ∈ strip2 uIn (uEps eps) (coordV n vE) at hp
    rw [strip2_eq_prod] at hp
    exact ⟨hMem.1, hMem.2.1, hpEq ▸ hpLow, hp.2.2⟩
  refine ⟨hSub, ?_⟩
  intro p hp
  obtain ⟨v, hv, hEq, _⟩ := hPhysical p hp
  have hp' : p ∈ Icc uIn (uEps eps) ×ˢ Icc (coordV n vE) 0 := by
    simpa only [S, strip2_eq_prod, vE] using hp
  have h := hSlope eps p.1 v he he16 hp'.1 hv.1 hv.2
  simp only [hEq] at h
  exact ⟨fun q => (hDeriv q (hSub hp)) ▸ h.1 q,
    (hDeriv .radialNull (hSub hp)) ▸ h.2⟩

end CriticalCollapse.Prio14
