module

public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem NCData RiiEps BondiConv2 Gt36

set_option autoImplicit false

theorem cin_strip_incoming_geometry (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ u ∈ Ico (-U) 0,
      ∃ E > 0, E ≤ 1 / 16 ∧ ∀ ε ∈ Ioo 0 E,
        let c := b0c n
        let a := vCurveEps c Λ ε u
        let b := vCurveEps c Λ ε (uEps ε)
        let S := RrChainC.firstStrip c Λ u ε
        let T := EpsChainB.firstStripV n c Λ u ε
        u < uEps ε ∧ a < b ∧ b < 0 ∧ Icc a b ⊆ Icc (u / 2) 0 ∧
        fixedUSlice S u = Icc a b ∧
        fixedUSlice T u = Icc (b0Vchart n a) (b0Vchart n b) ∧
        -1 ≤ b0Vchart n a ∧
        ∀ w : ℝ, (fixedUSlice S w).OrdConnected := by
  obtain ⟨U, hU, hU1, hgeom⟩ := source_first_cone_geometry n hn Λ hΛ
  obtain ⟨Ui, hUi, _, hinterval⟩ := source_matching_interval_subset n hn Λ hΛ
  refine ⟨min U Ui, lt_min hU hUi, (min_le_left _ _).trans hU1, ?_⟩
  intro u hu
  have huU : -U ≤ u := (neg_le_neg (min_le_left _ _)).trans hu.1
  have huUi : -Ui ≤ u := (neg_le_neg (min_le_right _ _)).trans hu.1
  obtain ⟨E, hE, hE16, hgeom⟩ := hgeom u huU hu.2
  obtain ⟨hEc, hcut⟩ := source_cutoff_after_cone hu.2
  let Ec := Real.log 2 / (|Real.log (-u)| + 1)
  refine ⟨min E Ec, lt_min hE hEc, (min_le_left _ _).trans hE16, ?_⟩
  intro ε hε c a b S T
  have he := hε.1
  have heE := hε.2.le.trans (min_le_left E Ec)
  have he16 := heE.trans hE16
  have he1 : ε < 1 := he16.trans_lt (by norm_num)
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he1.ne') (b0Par_c_pos n hn).ne'
  have hc (x : ℝ) : vCurveEps c Λ ε x = vCurve ((1 - ε) * b0c n) Λ x := by
    simp only [c, vCurveEps, zEps, cEps, alphaEps, vCurve, zC, alphaC, neg_mul, Real.rpow_eq_pow]
  have huCut : u < uEps ε := (hcut ε he (hε.2.le.trans (min_le_right E Ec))).1
  have hb : b < 0 := vCurveEps_neg c Λ ε _ hΛ hce (uEps_neg he)
  have ha : a < 0 := vCurveEps_neg c Λ ε _ hΛ hce hu.2
  have habChart := (hgeom ε he heE).2.1
  have htop : sourceStripEndpoint n Λ ε = b0Vchart n b := by
    change b0Vchart n (vCurve ((1 - ε) * b0c n) Λ (sourceConeCutoff ε)) = _
    rw [show b = vCurve ((1 - ε) * b0c n) Λ (sourceConeCutoff ε) from hc _]
  have hlo : b0Vchart n a = b0Vchart n (vCurve ((1 - ε) * b0c n) Λ u) := congrArg _ (hc _)
  rw [← hlo, htop] at habChart
  have hab : a < b := (b0Vchart_lt_iff (by omega) ha hb).1 habChart
  have hInterval : Icc a b ⊆ Icc (u / 2) 0 := by
    simpa only [a, b, hc, sourceConeCutoff, uEps] using hinterval u huUi hu.2 ε he he16
  have hSlice : ∀ w ∈ Icc u (uEps ε),
      fixedUSlice S w = Icc (vCurveEps c Λ ε w) b := by
    intro w hw
    ext v
    constructor
    · intro h
      change (w, v) ∈ S at h
      exact ⟨h.1.2.2.1, h.2⟩
    · intro h
      exact ⟨⟨hw.1, hw.2, h.1, h.2.trans hb.le⟩, h.2⟩
  have hT : firstStripSourceDomain n Λ u ε = T :=
    first_strip_source_eq_image (by omega) hΛ
  refine ⟨huCut, hab, hb, hInterval, hSlice u ⟨le_rfl, huCut.le⟩, ?_, ?_, ?_⟩
  · rw [← hT, first_strip_source_incoming_slice huCut.le, ← hlo, htop]
  · rw [hlo]
    exact (hgeom ε he heE).1
  · intro w
    by_cases hw : w ∈ Icc u (uEps ε)
    · rw [hSlice w hw]
      exact ordConnected_Icc
    · have hempty : fixedUSlice S w = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv => hw ?_
        change (w, v) ∈ S at hv
        exact ⟨hv.1.1, hv.1.2.1⟩
      rw [hempty]
      exact ordConnected_empty

/-- The fixed margin and the incoming part of the IIF-R estimate give
inclusion of the actual perturbed Bondi slice in the background interval. -/
theorem cin_radius_range {n : ℕ} {c Λ u ε a b d V₀ R : ℝ} {rε rb : ℝ × ℝ → ℝ}
    (hn : 1 ≤ n) (hd : 0 < d) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hsmall : ε ≤ d / (R + 1)) (hb : b < 0)
    (hslice : fixedUSlice (RrChainC.firstStrip c Λ u ε) u = Icc a b)
    (hcontain : Icc a b ⊆ Icc (u / 2) 0)
    (hmargin : ∀ v ∈ Icc (u / 2) 0,
      d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d)
    (hradius : ∀ z ∈ EpsChainB.firstStripV n c Λ u ε, z.1 = u →
      |rε (z.1, b0vOfV n z.2) - rb z| ≤ R * ε) :
    fixedUSlice (bondiMap rε '' RrChainC.firstStrip c Λ u ε) u ⊆ Icc 0 (rb (u, V₀)) := by
  rw [fixed_u_bondi_image, hslice]
  rintro ρ ⟨v, hv, rfl⟩
  have hvneg : v < 0 := hv.2.trans_lt hb
  have hvS : (u, v) ∈ RrChainC.firstStrip c Λ u ε := by
    change v ∈ fixedUSlice (RrChainC.firstStrip c Λ u ε) u
    rwa [hslice]
  have hpair := hradius (toUV n (u, v)) ⟨(u, v), hvS, rfl⟩ rfl
  change |rε (u, b0vOfV n (b0Vchart n v)) - rb (u, b0Vchart n v)| ≤ R * ε at hpair
  have hinv : b0vOfV n (b0Vchart n v) = v := background_inverse_chart_center hn hvneg
  rw [hinv] at hpair
  have hle := abs_le.mp hpair
  have hcoeff : R * ε ≤ d := by
    have h := (le_div_iff₀ (by positivity : 0 < R + 1)).mp hsmall
    nlinarith only [hε, h]
  obtain ⟨hl, hh⟩ := hmargin v (hcontain hv)
  exact ⟨by linarith only [hle.1, hcoeff, hl], by linarith only [hle.2, hcoeff, hh]⟩

end CriticalCollapse.Cond
