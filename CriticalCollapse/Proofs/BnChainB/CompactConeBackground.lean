module

public import CriticalCollapse.Proofs.BnChainB.FixedCompactRadiusPropagation
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Filter Function Topology B0 B0x287 BnChainA DoubleNull Geom
open scoped ContDiff

/-- Graph node BNCD-TU (BNCD-CLOSE §3.6, Data). The compact background
polygon in the fixed BNC coordinate retains positive outgoing radius
slope and the normalized centre lapse and radius derivative. -/
theorem bncdTU_background_on_common_polygon {n : ℕ} (hn : 1 ≤ n)
    {Λ a t vStar V0 : ℝ} (hat : a < t) (hts : t < vStar)
    (hs0 : vStar < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n a V0) Ω r φ)
    (hpos : ∀ p ∈ b0P n a V0, 0 < partialV (b0P n a V0) r p)
    (hcentre : ∀ u ∈ Icc a t,
      paperLapse n Ω (u,u) = 1 ∧
      partialV (b0P n a V0) r (u,b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1/2) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc a (H V0)
    let G := invFunOn H (Icc (b0VGamma n a) V0)
    let P := kM a t (H V0)
    let O := paperChartLapse J G Ω
    let R := paperChartField G r
    let F := paperChartField G φ
    IsDoubleNullSolution 3 Λ P O R F ∧
    (∀ p ∈ P, 0 < partialV P R p) ∧
    ∀ u ∈ Icc a t, O (u,u) = 1 ∧ partialV P R (u,u) = 1/2 := by
  intro H J G P O R F
  obtain ⟨_,hChart⟩ := bndO1_source_chart hn hat hts.le hs0 hV0.le
  let D := bndRetainedOldV n a t V0
  let I := Icc (b0VGamma n a) V0
  have hMono := (bnc01_common_smooth hn hs0).2.1
  have hTop : t < H V0 := by
    rw [← (show H (b0VGamma n t) = t from bnc01_common_centre hn hs0 hts.le)]
    exact hMono ((b0Vchart_neg (hts.trans hs0)).trans hV0)
  have hUD : UniqueDiffOn ℝ P := LocRi191.gtContU_uniqueDiff_kM hat hTop
  have hUDold : UniqueDiffOn ℝ D := hChart.symm.uniqueDiffOn_image (by norm_num) hUD
  have hSub : D ⊆ b0P n a V0 :=
    fun _ hp => ⟨hp.1,hp.2.1.trans_lt (hts.trans hs0),hp.2.2⟩
  have hOld := Model2.isDoubleNullSolution_mono hsol hSub hUDold
  have hChart' := bn05_chart_from_diffeo ordConnected_Icc
    (show (Icc a t).Nontrivial from
      ⟨a,⟨le_rfl,hat.le⟩,t,⟨hat.le,le_rfl⟩,hat.ne⟩)
    hChart.hg.symm hChart.sub
  have hEq : paperChartDomain (Icc a t) J G D = P := by
    ext p
    constructor
    · intro hp
      have he : H (G p.2) = p.2 := hChart.hg.rightInvOn hp.1.2
      have h := (hChart.mem_image hp.2).1
      change (p.1,H (G p.2)) ∈ P at h
      simpa only [he,Prod.mk.eta] using h
    · intro hp
      exact ⟨hChart.symm.sub hp,(hChart.mem hp).1⟩
  have hNew := bn05_paper_representation hChart' hOld
  rw [hEq] at hNew hChart'
  have hDerivative (p : ℝ × ℝ) (hp : p ∈ P) :
      partialV (b0P n a V0) r (p.1,G p.2) =
        derivWithin H I (G p.2) * partialV P R p := by
    have hp' : (p.1,G p.2) ∈ D := (hChart.mem hp).1
    rw [← Model2.partialV_subset hSub hUDold hp'
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp'))]
    exact (partials_r_of_reparam (k := 3) hChart' (by norm_num) hNew.2.1
      (hNew.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp).2
  refine ⟨hNew,?_,?_⟩
  · intro p hp
    have h : 0 < partialV (b0P n a V0) r (p.1,G p.2) :=
      hpos _ (hSub (hChart.mem hp).1)
    rw [hDerivative p hp] at h
    exact pos_of_mul_pos_right h
      (hChart.hg.derivWithin_pos (by norm_num) (hChart.hg.mapsTo_inv (hChart.symm.sub hp).2)).le
  · intro u hu
    have hp : (u,u) ∈ P := ⟨hu.1,hu.2,le_rfl,hu.2.trans hTop.le⟩
    have hu0 := hu.2.trans_lt (hts.trans hs0)
    let V := b0VGamma n u
    have hHV : H V = u := bnc01_common_centre hn hs0 (hu.2.trans hts.le)
    have hV : V ∈ I := by
      refine ⟨(b0Vchart_le_iff hn (hat.trans (hts.trans hs0)) hu0).2 hu.1,
        (b0Vchart_neg hu0).le.trans hV0.le⟩
    have hGV : G u = V := by rw [← hHV]; exact hChart.hg.leftInvOn hV
    have hVneg : V < 0 := b0Vchart_neg hu0
    have hInv : GammaCe.inverseOutgoingChart n V = u := bnc01_power_inverse hn hu0
    have hNear : H =ᶠ[nhds V] GammaCe.inverseOutgoingChart n := by
      have hCont := (GammaCe.inverseOutgoingChart_hasDerivAt n V).continuousAt
      filter_upwards [gt_mem_nhds hVneg,hCont.eventually
        (gt_mem_nhds (show GammaCe.inverseOutgoingChart n V < vStar from
          hInv.symm ▸ hu.2.trans_lt hts))] with W hW hWs
      simp only [H,bnc01CommonCoordinate,ite_eq_left hW]
      exact bnc01_coordinate_eq_identity hs0 (bnc01_power_chart hn).1
        (bnc01_power_chart hn).2 hWs.le
    have hJ : derivWithin H I V = 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) := by
      rw [((GammaCe.inverseOutgoingChart_hasDerivAt n V).congr_of_eventuallyEq
        hNear).hasDerivWithinAt.derivWithin (hChart.hg.uniqueDiffOn V hV),
        GammaCe.outgoingJacobian_sourceFormula n hVneg]
      congr 2
      rw [Nat.cast_sub (show 1 ≤ 2*n by omega)]
      push_cast
      ring
    have hRecip := hChart.hg.derivWithin_inv_mul (by norm_num : 1 ≤ 4) hV
    change derivWithin G J (H V) * derivWithin H I V = 1 at hRecip
    rw [hHV,hJ] at hRecip
    have hJpos : 0 < 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) := by
      rw [← hJ]
      exact hChart.hg.derivWithin_pos (by norm_num) hV
    have hGJ : derivWithin G J u = (2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1))⁻¹ :=
      (eq_div_iff hJpos.ne').mpr hRecip |>.trans (one_div _)
    have hO := (hcentre u hu).1
    change Ω (u,V) / (2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)) = 1 at hO
    have hR := (hcentre u hu).2
    have hD := hDerivative (u,u) hp
    change partialV (b0P n a V0) r (u,G u) =
      derivWithin H I (G u) * partialV P R (u,u) at hD
    rw [hGV,hJ] at hD
    refine ⟨?_,?_⟩
    · change Ω (u,G u)*derivWithin G J u = 1
      rw [hGV,hGJ,← div_eq_mul_inv]
      exact hO
    · change partialV (b0P n a V0) r (u,V) /
        (2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)) = 1/2 at hR
      rw [hD,mul_comm, mul_div_cancel_right₀ _ hJpos.ne'] at hR
      exact hR

end CriticalCollapse.BnChainB
