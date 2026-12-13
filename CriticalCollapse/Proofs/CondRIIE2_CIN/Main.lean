module

public import CriticalCollapse.Proofs.Skel.RIIE2_CIN
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip
public import CriticalCollapse.Proofs.Skel.RIIE1_CIN
import CriticalCollapse.Proofs.Prio12.Strip2PrescribedSourceRun
import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
import CriticalCollapse.Proofs.RiiEps.RadialValueTransfer
import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BdFam BondiConv2 Elem Gt36 NCData RiiEps Rrx294

set_option autoImplicit false

private theorem cone_derivative {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {u a b v : ℝ} (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hF : DifferentiableWithinAt ℝ F D (u, v)) :
    HasDerivWithinAt (fun w => F (u, w)) (partialV D F (u, v)) (Icc a b) v :=
  hF.hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v (Icc a b) u).prodMk (hasDerivWithinAt_id v (Icc a b))) hmap

private theorem cone_change {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {u a b v M : ℝ} (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hv : v ∈ Icc a b) (hF : DifferentiableOn ℝ F D)
    (hder : ∀ w ∈ Icc a b, |partialV D F (u, w)| ≤ M) :
    |F (u, v) - F (u, a)| ≤ M * (v - a) := by
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun w hw => cone_derivative hmap (hF _ (hmap hw)))
      (fun w hw => by simpa only [Real.norm_eq_abs] using hder w (Ico_subset_Icc_self hw)) v hv

private theorem cone_strictMono {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D) (hr : DifferentiableOn ℝ r D)
    (hpos : ∀ w ∈ Icc a b, 0 < partialV D r (u, w)) :
    StrictMonoOn (fun w => r (u, w)) (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun _ hw => (cone_derivative hmap (hr _ (hmap hw))).continuousWithinAt)
    (fun _ hw => (cone_derivative hmap (hr _ (hmap (interior_subset hw)))).mono interior_subset)
    (fun _ hw => hpos _ (interior_subset hw))

/-- The first two radial jets on the closed slice use the frozen derivatives
of the solution. Only positivity along the slice is required. -/
private theorem cone_radial_jets {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a < b) (hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) D)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : ∀ w ∈ Icc a b, 0 < partialV D r (u, w)) :
    let R := fun w => r (u, w)
    let J := R '' Icc a b
    let f := radialSliceData r φ u a b
    StrictMonoOn R (Icc a b) ∧
      ∀ i : ℕ, i ≤ 2 → ∀ w ∈ Icc a b,
        iteratedDerivWithin i f J (R w) = ((BdBondi.radial D r)^[i]) φ (u, w) := by
  intro R J f
  have hr' := hr.differentiableOn (by norm_num)
  have hmono := cone_strictMono hmap hr' hpos
  have hpath (k : ℕ) : ContDiff ℝ k (fun w : ℝ => (u, w)) :=
    contDiff_const.prodMk contDiff_id
  have hR : ContDiffOn ℝ 3 R (Icc a b) := hr.comp (hpath 3).contDiffOn hmap
  have hRv (w : ℝ) (hw : w ∈ Icc a b) :
      derivWithin R (Icc a b) w = partialV D r (u, w) :=
    (cone_derivative hmap (hr' _ (hmap hw))).derivWithin (uniqueDiffOn_Icc hab w hw)
  obtain ⟨_, _, hInv, _, _⟩ := radial_compact_chart hab hR hR
    (fun w hw => hRv w hw ▸ hpos w hw)
  have hJ : J = Icc (R a) (R b) :=
    hR.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  have hInvJ : ContDiffOn ℝ 1 (Function.invFunOn R (Icc a b)) J := by
    rw [hJ]
    exact hInv.of_le (by norm_num)
  have hpull (F : ℝ × ℝ → ℝ) (w : ℝ) (hw : w ∈ Icc a b) :
      radialSliceData r F u a b (R w) = F (u, w) := by
    simp only [radialSliceData, R, hmono.injOn.leftInvOn_invFunOn hw]
  have hfirst (F : ℝ × ℝ → ℝ)
      (hF : ∀ w ∈ Icc a b, DifferentiableWithinAt ℝ F D (u, w))
      (hFslice : ContDiffOn ℝ 1 (fun w : ℝ => F (u, w)) (Icc a b))
      (w : ℝ) (hw : w ∈ Icc a b) :
      derivWithin (radialSliceData r F u a b) J (R w) = BdBondi.radial D r F (u, w) := by
    have hprofile : ContDiffOn ℝ 1 (radialSliceData r F u a b) J :=
      hFslice.comp hInvJ (surjOn_image R _).mapsTo_invFunOn
    have he := radialFirst (r := R)
      (hprofile.differentiableOn (by norm_num) _ (mem_image_of_mem _ hw))
      (hR.differentiableOn (by norm_num) w hw) (mapsTo_image R _) (by rw [hRv w hw]; exact (hpos w hw).ne')
    have hEq : EqOn (radialSliceData r F u a b ∘ R) (fun v => F (u, v)) (Icc a b) :=
      fun v hv => hpull F v hv
    have hFv := (cone_derivative hmap (hF w hw)).derivWithin (uniqueDiffOn_Icc hab w hw)
    rw [derivWithin_congr hEq (hEq hw), hRv w hw, hFv] at he
    exact he
  have hφ₁ : ContDiffOn ℝ 1 φ D := hφ.of_le (by norm_num)
  have hφfirst := hfirst φ (fun w hw => hφ₁.differentiableOn (by norm_num) _ (hmap hw))
    (hφ₁.comp (hpath 1).contDiffOn hmap)
  have hRad (w : ℝ) (hw : w ∈ Icc a b) :
      ContDiffWithinAt ℝ 1 (BdBondi.radial D r φ) D (u, w) :=
    (Calc.contDiffOn_partialV hD hφ _ (hmap hw)).div
      (Calc.contDiffOn_partialV hD (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r D) _ (hmap hw))
      (hpos w hw).ne'
  have hRadSlice : ContDiffOn ℝ 1 (fun w => BdBondi.radial D r φ (u, w)) (Icc a b) :=
    fun w hw => (hRad w hw).comp w (hpath 1).contDiffWithinAt hmap
  have hEq : EqOn (derivWithin f J) (radialSliceData r (BdBondi.radial D r φ) u a b) J := by
    rintro ρ ⟨w, hw, rfl⟩
    exact (hφfirst w hw).trans (hpull _ w hw).symm
  refine ⟨hmono, ?_⟩
  intro i hi w hw
  interval_cases i
  · simpa only [iteratedDerivWithin_zero, Function.iterate_zero, id_eq] using hpull φ w hw
  · simpa only [iteratedDerivWithin_one, Function.iterate_one] using hφfirst w hw
  · rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hEq (hEq (mem_image_of_mem _ hw))]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      hfirst (BdBondi.radial D r φ) (fun v hv => (hRad v hv).differentiableWithinAt (by norm_num))
        hRadSlice w hw

/-- Injectivity on the chosen cone suffices to identify the inverse of the
two-dimensional Bondi map at each point of that cone. -/
private theorem cone_bondi_value {S : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {u v : ℝ} (hv : (u, v) ∈ S) (hinj : InjOn (fun w => r (u, w)) (fixedUSlice S u)) :
    φ (Function.invFunOn (bondiMap r) S (u, r (u, v))) = φ (u, v) := by
  have himage : (u, r (u, v)) ∈ bondiMap r '' S := ⟨(u, v), hv, rfl⟩
  have hp := (surjOn_image (bondiMap r) S).mapsTo_invFunOn himage
  have hright := (surjOn_image (bondiMap r) S).rightInvOn_invFunOn himage
  generalize Function.invFunOn (bondiMap r) S (u, r (u, v)) = p at hp hright ⊢
  obtain ⟨s, w⟩ := p
  have hs : s = u := congrArg Prod.fst hright
  subst s
  have hw : w = v := hinj hp hv (congrArg Prod.snd hright)
  subst w
  rfl

private theorem strip_one_slice {c Λ u ε : ℝ} (hu : u ≤ uEps ε)
    (hv : epsilonSeam c Λ ε ≤ 0) :
    fixedUSlice (RrChainC.firstStrip c Λ u ε) u =
      Icc (vCurveEps c Λ ε u) (epsilonSeam c Λ ε) := by
  ext v
  constructor
  · intro h
    change (u, v) ∈ RrChainC.firstStrip c Λ u ε at h
    exact ⟨h.1.2.2.1, h.2⟩
  · intro h
    exact ⟨⟨le_rfl, hu, h.1, h.2.trans hv⟩, h.2⟩

private theorem strip_width {χ : ℝ → ℝ} {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (hχ0 : χ 0 = 0) (hχa : χ a < 0)
    (hder : ∀ v ∈ Icc a 0, ∃ j, HasDerivWithinAt χ j (Icc a 0) v ∧ k ≤ j) :
    |a| ≤ k⁻¹ * |χ a| := by
  have hc : ContinuousOn χ (Icc a 0) :=
    fun v hv => ((hder v hv).choose_spec.1).continuousWithinAt
  have hd : ∀ v (hv : v ∈ interior (Icc a 0)),
      HasDerivAt χ (hder v (interior_subset hv)).choose v :=
    fun v hv => (hder v (interior_subset hv)).choose_spec.1.hasDerivAt
      (mem_interior_iff_mem_nhds.mp hv)
  have hbound := (convex_Icc a 0).mul_sub_le_image_sub_of_le_deriv hc
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => by rw [(hd v hv).deriv]; exact (hder v (interior_subset hv)).choose_spec.2)
    a (left_mem_Icc.mpr ha.le) 0 (right_mem_Icc.mpr ha.le) ha.le
  rw [abs_of_neg ha, abs_of_neg hχa, ← div_eq_inv_mul, le_div_iff₀ hk]
  rw [hχ0] at hbound
  simpa only [zero_sub, mul_comm] using hbound

set_option linter.unusedVariables false in
/-- C5 on the fixed cone. The target interface supplies the predecessor
radius, seam convergence, and strip difference estimates on the actual
solutions. The radius shift is taken inside the fixed background interval. -/
theorem RIIE2_CIN_of_skel
    (h_IIF_R : CriticalCollapse.Skel.IIF_R)
    (h_P_region_ii_epsilon_part_2_proposition_bondi_differences_strip :
      CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip)
    (h_RIIE1_CIN : CriticalCollapse.Skel.RIIE1_CIN) : CriticalCollapse.Skel.RIIE2_CIN := by
  intro n hn Λ hΛ c α
  obtain ⟨ηR, hηR, hηcap, _⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨ηC, hηC, _, _⟩ := h_RIIE1_CIN n hn Λ hΛ
  refine ⟨min ηR ηC, lt_min hηR hηC, (min_le_left _ _).trans hηcap, ?_⟩
  intro η hη θ κ₁ hκ₁ κ₂ hκ₂ CG hCG Cr hCr CBD hCBD
  obtain ⟨U, hU, hU1, _⟩ :=
    h_P_region_ii_epsilon_part_2_proposition_bondi_differences_strip
      n hn Λ hΛ η hη.1 CG hCG κ₁ hκ₁ κ₂ hκ₂ Cr hCr CBD hCBD
  refine ⟨U, hU, hU1, ?_⟩
  intro εP1 hεP1 εP4 hεP4 ε₅ hε₅ u hu εin hεin Cbg hCbg Ccin hCcin d hd x R W εRR εCone
  let M := CG * (x^(c^2 + 2) + 1)
  let Mφ := CG * (x^(c^2 + 1) + x^(-(1 / 2 : ℝ)))
  let H := x^(-(1 : ℝ) - η) + x^(-(2 : ℝ) - η) + x^(-20 : ℝ)
  let A := Ccin + Cbg * R + Cbg
  let P := A + (1 + κ₁⁻¹) * Mφ + CBD * H
  have hx : 0 < x := abs_pos.mpr hu.2.ne
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hCG0 : 0 < CG := zero_lt_one.trans_le hCG
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpowR : 0 ≤ 2 * (n : ℝ) - 1 := by linarith only [hnR]
  have hpowφ : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMφ : 0 ≤ Mφ := by dsimp only [Mφ]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P + Cbg * (R + W) + Cbg, by positivity, ?_⟩
  intro V₀ hV₀ Ωb rb φb DB Dv hsol hcenter J r₀ f hf hjets hmatch hposB
    ε hε hεu b vε Vε χ Wε S₁ SB S₂ hub hb hVε hWε hwidth hSB hχ hχder hB
    D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ hS₁ hsol₁ hS₂ hsol₂ hpos₁ hE hseam hrseam
    B₁ J₁ f₁ hcin hBD B₂ J₂ f₂
  have hsmall : ε ≤ min εin (min 1 (d / (2 * (R + W + 1)))) :=
    hε.2.le.trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsq : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε.1.le (sub_nonneg.mpr hε1)]
  have huI : u ∈ Icc u b := ⟨le_rfl, hub.le⟩
  have hVa : Vε ∈ Icc Vε 0 := left_mem_Icc.mpr hVε.le
  have hend : 0 < rb (u, V₀) := by linarith [(hB _ hVa).1, (hB _ hVa).2.1]
  have hmapB : MapsTo (fun V : ℝ => (u, V)) (Icc Vε 0) DB :=
    fun V hV => (hSB ⟨huI, hV⟩).1
  have hmapE : MapsTo (fun w : ℝ => (u, w)) (Icc Wε 0) D₂ :=
    fun w hw => (hS₂ ⟨huI, hw⟩).1
  have hsubB : Icc Vε 0 ⊆ Icc (b0VGamma n u) V₀ := fun V hV =>
    (hmapB hV).2.2
  have hmapFull : MapsTo (fun V : ℝ => (u, V)) (Icc (b0VGamma n u) V₀) DB :=
    fun _ hV => ⟨le_rfl, hu.2, hV⟩
  have rbreg := hsol.2.2.2.1
  have φbreg := hsol.2.2.2.2.1
  have r₂reg := hsol₂.2.2.2.1
  have φ₂reg := hsol₂.2.2.2.2.1
  have hmonoB := cone_strictMono hmapFull (rbreg.differentiableOn (by norm_num)) hposB
  have hmemB (V : ℝ) (hV : V ∈ Icc Vε 0) : rb (u, V) ∈ J :=
    ⟨hd.le.trans (hB V hV).1, (hB V hV).2.1.trans (sub_le_self _ hd.le)⟩
  have hJbg : (fun V => rb (u, V)) '' Icc Vε 0 ⊆ J := by
    rintro ρ ⟨V, hV, rfl⟩
    exact hmemB V hV
  have hbgSlice := cone_radial_jets hVε hmapB hsol.2.1 (rbreg.of_le (by norm_num))
    (φbreg.of_le (by norm_num)) (fun V hV => hposB V (hsubB hV))
  have hbgJets (i : ℕ) (hi : i ≤ 2) (V : ℝ) (hV : V ∈ Icc Vε 0) :
      iteratedDerivWithin i f J (rb (u, V)) = ((BdBondi.radial DB rb)^[i]) φb (u, V) := by
    rw [← background_restricted_slice_jets hVε hmonoB hsubB
      (rbreg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmapB)
      hJbg hend hf i (by omega) _ (mem_image_of_mem _ hV)]
    exact hbgSlice.2 i hi V hV
  have hEpos (w : ℝ) (hw : w ∈ Icc Wε 0) : 0 < partialV D₂ r₂ (u, w) := by
    apply lt_of_lt_of_le _ (hE w hw).1
    positivity
  have hEjets := cone_radial_jets hWε hmapE hsol₂.2.1 (r₂reg.of_le (by norm_num))
    (φ₂reg.of_le (by norm_num)) hEpos
  have hslice₂ : fixedUSlice S₂ u = Icc Wε 0 := by
    ext w
    exact ⟨fun hw => hw.2, fun hw => ⟨huI, hw⟩⟩
  have hJ₂ : J₂ = (fun w => r₂ (u, w)) '' Icc Wε 0 := by
    change fixedUSlice (bondiMap r₂ '' S₂) u = _
    rw [fixed_u_bondi_image, hslice₂]
  have hEq₂ : EqOn f₂ (radialSliceData r₂ φ₂ u Wε 0) J₂ := by
    rw [hJ₂]
    rintro ρ ⟨w, hw, rfl⟩
    rw [radialSliceData, hEjets.1.injOn.leftInvOn_invFunOn hw]
    exact cone_bondi_value (show (u, w) ∈ S₂ from ⟨huI, hw⟩)
      (by rw [hslice₂]; exact hEjets.1.injOn)
  have hstripJets (i : ℕ) (hi : i ≤ 2) (w : ℝ) (hw : w ∈ Icc Wε 0) :
      iteratedDerivWithin i f₂ J₂ (r₂ (u, w)) = ((BdBondi.radial D₂ r₂)^[i]) φ₂ (u, w) := by
    have hm : r₂ (u, w) ∈ J₂ := by
      rw [hJ₂]
      exact mem_image_of_mem _ hw
    rw [iteratedDerivWithin_congr (n := i) hEq₂ hm, hJ₂]
    exact hEjets.2 i hi w hw
  have hVwidth : |Vε| ≤ κ₁⁻¹ * |Wε| := strip_width hVε hκ₁
    (by simp [χ, tildeV]) hWε (fun V hV => ⟨_, (hχder V hV).1, (hχder V hV).2.1⟩)
  have habsV (V : ℝ) (hV : V ∈ Icc Vε 0) : |V| ≤ 1 := by
    have hbase : -1 ≤ b0VGamma n u := by
      have hu1 : |u| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu.1, hU1]
      exact neg_le_neg (Real.rpow_le_one (abs_nonneg u) hu1 (chartExp_pos (by omega : 1 ≤ n)).le)
    rw [abs_of_nonpos hV.2]
    linarith [hbase.trans (hsubB hV).1]
  have habsW (w : ℝ) (hw : w ∈ Icc Wε 0) : |w| ≤ 1 := by
    rw [abs_of_nonpos hw.2]
    have hh := hwidth.trans (hεsq.trans hε1)
    rw [abs_of_neg hWε] at hh
    linarith [hw.1]
  have hrB (V : ℝ) (hV : V ∈ Icc Vε 0) : |partialV DB rb (u, V)| ≤ M := by
    rw [abs_of_pos (hposB V (hsubB hV))]
    apply (hB V hV).2.2.1.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_one (abs_nonneg V) (habsV V hV) hpowR)) hCG0.le
  have hrE (w : ℝ) (hw : w ∈ Icc Wε 0) : |partialV D₂ r₂ (u, w)| ≤ M := by
    rw [abs_of_pos (hEpos w hw)]
    apply (hE w hw).2.1.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_one (abs_nonneg w) (habsW w hw) hpowR)) hCG0.le
  have hφB (V : ℝ) (hV : V ∈ Icc Vε 0) : |partialV DB φb (u, V)| ≤ Mφ := by
    apply (hB V hV).2.2.2.trans
    have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_one (abs_nonneg V) (habsV V hV) hpowφ)
      (Real.rpow_nonneg hx.le (-(1 / 2 : ℝ)))
    rw [one_mul] at hh
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hCG0.le
  have hφE (w : ℝ) (hw : w ∈ Icc Wε 0) : |partialV D₂ φ₂ (u, w)| ≤ Mφ := by
    apply (hE w hw).2.2.trans
    have hh := mul_le_mul_of_nonneg_right
      (Real.rpow_le_one (abs_nonneg w) (habsW w hw) hpowφ)
      (Real.rpow_nonneg hx.le (-(1 / 2 : ℝ)))
    rw [one_mul] at hh
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hCG0.le
  have hpairR (V : ℝ) (hV : V ∈ Icc Vε 0) (w : ℝ) (hw : w ∈ Icc Wε 0) :
      |r₂ (u, w) - rb (u, V)| ≤ R * ε + W * ε^2 := by
    have h₁ := cone_change hmapE hw (r₂reg.differentiableOn (by norm_num)) hrE
    have h₂ := cone_change hmapB hV (rbreg.differentiableOn (by norm_num)) hrB
    have h₃ : |r₂ (u, Wε) - rb (u, Vε)| ≤ R * ε := (hseam u huI).1 ▸ hrseam
    have ht₁ : w - Wε ≤ |Wε| := by rw [abs_of_neg hWε]; linarith [hw.2]
    have ht₂ : V - Vε ≤ κ₁⁻¹ * |Wε| := by
      apply le_trans _ hVwidth
      rw [abs_of_neg hVε]
      linarith [hV.2]
    calc
      _ ≤ |r₂ (u, w) - r₂ (u, Wε)| + |r₂ (u, Wε) - rb (u, Vε)| +
          |rb (u, Vε) - rb (u, V)| := by
        exact (abs_sub_le _ (rb (u, Vε)) _).trans
          (add_le_add (abs_sub_le _ (r₂ (u, Wε)) _) le_rfl)
      _ ≤ R * ε + W * ε^2 := by
        rw [abs_sub_comm (rb (u, Vε))]
        have hwt : W = M + M * κ₁⁻¹ := by dsimp only [W, M]; ring
        rw [hwt]
        linarith [h₁.trans (mul_le_mul_of_nonneg_left (ht₁.trans hwidth) hM),
          h₂.trans (mul_le_mul_of_nonneg_left
            (ht₂.trans (mul_le_mul_of_nonneg_left hwidth (inv_nonneg.mpr hκ₁.le))) hM), h₃]
  have hmemE (V : ℝ) (hV : V ∈ Icc Vε 0) (w : ℝ) (hw : w ∈ Icc Wε 0) :
      r₂ (u, w) ∈ J :=
    (radius_margin hd hR hW hε.1.le hsmall
      (by simpa only [zero_add] using ⟨(hB V hV).1, (hB V hV).2.1⟩ : 0 + d ≤ rb (u, V) ∧
        rb (u, V) ≤ rb (u, V₀) - d) (hpairR V hV w hw)).2.2.1
  have hseamOrder : vCurveEps c Λ ε u ≤ vε := by
    have habs : |b| ≤ |u| := by rw [abs_of_neg hb, abs_of_neg hu.2]; linarith
    have hexp : 0 ≤ 1 + alphaEps c ε / (cEps c ε)^2 := by
      unfold alphaEps
      positivity
    change vCurveEps c Λ ε u ≤ vCurveEps c Λ ε b
    unfold vCurveEps
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (abs_nonneg b) habs hexp)
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (abs_nonneg Λ) _))
  have hvε : vε ≤ 0 := by
    change vCurveEps c Λ ε b ≤ 0
    unfold vCurveEps
    have h4 : 0 ≤ (4 : ℝ) ^ zEps c ε := by positivity
    have hΛp : 0 ≤ |Λ| ^ (1 / (cEps c ε)^2) := by positivity
    have huP : 0 ≤ |b| ^ (1 + alphaEps c ε / (cEps c ε)^2) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h4) hΛp) huP
  have hslice₁ := strip_one_slice (c := c) (Λ := Λ) hub.le hvε
  have hs₁ (v : ℝ) (hv : v ∈ Icc (vCurveEps c Λ ε u) vε) : (u, v) ∈ S₁ := by
    change v ∈ fixedUSlice S₁ u
    rwa [hslice₁]
  have hposSlice₁ : InjOn (fun v => r₁ (u, v)) (fixedUSlice S₁ u) := by
    rw [hslice₁]
    exact (cone_strictMono (fun v hv => hS₁ (hs₁ v hv))
      (hsol₁.2.2.2.1.differentiableOn (by norm_num))
      (fun v hv => hpos₁ v (hs₁ v hv))).injOn
  have hseam₁ := hs₁ vε ⟨hseamOrder, le_rfl⟩
  have hrad₁ : r₁ (u, vε) ∈ J₁ := ⟨(u, vε), hseam₁, rfl⟩
  have hfirstValue : |φ₁ (u, vε) - f (r₁ (u, vε))| ≤ Ccin * ε := by
    have h := hcin.2 _ hrad₁ 0 (by omega)
    simpa only [iteratedDerivWithin_zero, f₁, B₁, cone_bondi_value hseam₁ hposSlice₁] using h
  have hpairedSeam : |φ₂ (u, Wε) - (1 - ε) * φb (u, Vε)| ≤ A * ε := by
    rw [(hseam u huI).2, ← backgroundConeData_at_radius (phi := φb) hmonoB (hsubB hVa)]
    exact paired_boundary_value hend (hcin.1 hrad₁) (hmemB Vε hVa) hf hjets
      hCbg.le hε.1.le hfirstValue hrseam
  have hscalar (V : ℝ) (hV : V ∈ Icc Vε 0) (w : ℝ) (hw : w ∈ Icc Wε 0) :
      |φ₂ (u, w) - (1 - ε) * φb (u, V)| ≤ P * ε := by
    have h₁ := cone_change hmapE hw (φ₂reg.differentiableOn (by norm_num)) hφE
    have h₂ := cone_change hmapB hV (φbreg.differentiableOn (by norm_num)) hφB
    have hw' : w - Wε ≤ ε := by
      have hh := hwidth.trans hεsq
      rw [abs_of_neg hWε] at hh
      linarith [hw.2]
    have hV' : V - Vε ≤ κ₁⁻¹ * ε := by
      have hh := hVwidth.trans (mul_le_mul_of_nonneg_left
        (hwidth.trans hεsq) (inv_nonneg.mpr hκ₁.le))
      rw [abs_of_neg hVε] at hh
      linarith [hV.2]
    calc
      _ ≤ |φ₂ (u, w) - φ₂ (u, Wε)| +
          |φ₂ (u, Wε) - (1 - ε) * φb (u, Vε)| +
          |(1 - ε) * (φb (u, Vε) - φb (u, V))| := by
        have ht := (abs_sub_le (φ₂ (u, w)) ((1 - ε) * φb (u, Vε)) ((1 - ε) * φb (u, V))).trans
          (add_le_add (abs_sub_le (φ₂ (u, w)) (φ₂ (u, Wε)) _) le_rfl)
        rwa [← mul_sub] at ht
      _ ≤ P * ε := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1), abs_sub_comm (φb (u, Vε))]
        have hh : (1 - ε) * |φb (u, V) - φb (u, Vε)| ≤ Mφ * (κ₁⁻¹ * ε) :=
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hε.1])).trans
            (h₂.trans (mul_le_mul_of_nonneg_left hV' hMφ))
        dsimp only [P]
        linarith [h₁.trans (mul_le_mul_of_nonneg_left hw' hMφ), hpairedSeam, hh,
          mul_nonneg (mul_nonneg hCBD.le hH) hε.1.le]
  refine ⟨?_, ?_⟩
  · rw [hJ₂]
    rintro ρ ⟨w, hw, rfl⟩
    exact hmemE Vε hVa w hw
  intro ρ hρ i hi
  rw [hJ₂] at hρ
  obtain ⟨w, hw, rfl⟩ := hρ
  obtain ⟨V, hV, rfl⟩ := hχ.2.2 hw
  have hw := hχ.1 hV
  have hshift : |r₂ (u, χ V) - rb (u, V)| ≤ (R + W) * ε := by
    have hh := hpairR V hV (χ V) hw
    nlinarith only [hh, mul_le_mul_of_nonneg_left hεsq hW]
  have hpair : |iteratedDerivWithin i f₂ J₂ (r₂ (u, χ V)) -
      (1 - ε) * iteratedDerivWithin i f J (rb (u, V))| ≤ P * ε := by
    rw [hstripJets i hi (χ V) hw, hbgJets i hi V hV]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa only [Function.iterate_zero, id_eq] using hscalar V hV (χ V) hw
    let j : Fin 2 := ⟨i - 1, by omega⟩
    have hj : j.val + 1 = i := by dsimp only [j]; omega
    have hpow : x^(-(i : ℝ) - η) + x^(-20 : ℝ) ≤ H := by
      have hi' : i = 1 ∨ i = 2 := by omega
      rcases hi' with h | h
      · simp only [h, Nat.cast_one, H]
        linarith only [show 0 ≤ x^(-(2 : ℝ) - η) by positivity]
      · simp only [h, Nat.cast_ofNat, H]
        linarith only [show 0 ≤ x^(-(1 : ℝ) - η) by positivity]
    have hhalf : |Wε|^(1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (hwidth.trans (hεsq.trans hε1)) (by norm_num)
    have hh := hBD V hV j
    change |((BdBondi.radial D₂ r₂)^[j.val + 1]) φ₂ (u, χ V) -
      (1 - ε) * ((BdBondi.radial DB rb)^[j.val + 1]) φb (u, V)| ≤
      CBD * (ε * x^(-((j.val : ℝ) + 1) - η) + ε * |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ)) at hh
    have hcast : (j.val : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hj
    rw [hj, hcast] at hh
    exact hh.trans (by
      have hrem := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhalf hε.1.le) (show 0 ≤ x^(-20 : ℝ) by positivity)
      have hbnd := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCBD.le hε.1.le)
      have hrem' := mul_le_mul_of_nonneg_left hrem hCBD.le
      dsimp only [P]
      nlinarith only [hbnd, hrem', mul_nonneg hA.le hε.1.le,
        mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + κ₁⁻¹) hMφ) hε.1.le])
  exact common_radius_single_jet hend (hmemE V hV (χ V) hw) (hmemB V hV) hf hjets
    hCbg.le hε.1.le hε1 hshift hi hpair

end CriticalCollapse.Cond
