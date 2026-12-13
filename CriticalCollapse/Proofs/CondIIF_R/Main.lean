module

public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripSourceSlice
public import CriticalCollapse.Proofs.MiscBGB.FirstStripThreeRadius
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIBounds
public import CriticalCollapse.Proofs.MiscBGB.FirstStripVerticalGeometry
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.Trans.H4Commuted

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
import CriticalCollapse.Proofs.CondO2_BOOT.PrescribedSlope

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain MiscBGB DoubleNull Gt36

set_option autoImplicit false

private theorem firstStrip_membership {c Λ uIn ε : ℝ}
    (hEnd : vCurveEps c Λ ε (uEps ε) < 0) (p : ℝ × ℝ) :
    p ∈ RrChainC.firstStrip c Λ uIn ε ↔
      p.1 ∈ Icc uIn (uEps ε) ∧ vCurveEps c Λ ε p.1 ≤ p.2 ∧
        p.2 ≤ vCurveEps c Λ ε (uEps ε) := by
  constructor
  · rintro ⟨⟨hIn, hu, hLow, _⟩, hHigh⟩
    exact ⟨⟨hIn, hu⟩, hLow, hHigh⟩
  · rintro ⟨⟨hIn, hu⟩, hLow, hHigh⟩
    exact ⟨⟨hIn, hu, hLow, hHigh.trans hEnd.le⟩, hHigh⟩

private theorem commonStrip_eq {n : ℕ} {c Λ uIn ε : ℝ}
    (hEnd : vCurveEps c Λ ε (uEps ε) < 0) :
    EpsChainB.firstStripV n c Λ uIn ε = firstStripCommonDomain n c Λ ε uIn := by
  change toUV n '' RrChainC.firstStrip c Λ uIn ε = _
  congr 1
  exact Set.ext (firstStrip_membership hEnd)

/-- Restrict a solution to the physical strip and change to the background outgoing
coordinate. The derivative and lapse rows retain their original ambient domains. -/
private theorem radiusChart {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} {S T D : Set (ℝ × ℝ)}
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hT : T = toUV n '' S) (hUnique : UniqueDiffOn ℝ T)
    (hNeg : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hr : ∀ p ∈ S, rV (toUV n p) = r p)
    (hφ : ∀ p ∈ S, φV (toUV n p) = φ p)
    (hΩ : ∀ p ∈ S, ΩV (toUV n p) =
      Ω p * (2 * (n : ℝ) * |(toUV n p).2| ^ (2 * (n : ℝ) - 1))) :
    IsDoubleNullSolution 2 Λ T ΩV rV φV ∧
    ∀ p ∈ S,
      partialU T rV (toUV n p) = partialU D r p ∧
      partialV T rV (toUV n p) = chartVPartial n (b0c n ^ 2) D r p ∧
      bondiGamma T ΩV rV (toUV n p) = Model2.renormLapse D Ω r p := by
  have hId : IsIncrDiffeoOn 3 (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ, ordConnected_univ, nontrivial_univ,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun _ _ => rfl, fun _ _ => rfl,
      contDiffOn_id, contDiffOn_id, strictMono_id.strictMonoOn _⟩
  let chart : IsNullReparam 3 id id (b0Vchart n) (b0vOfV n)
      univ univ (Iio 0) (Iio 0) S T :=
    ⟨hId, background_power_chart 3 hn, fun p hp => ⟨mem_univ _, hNeg p hp⟩, hT⟩
  have hS := chart.symm.uniqueDiffOn_image (by decide) hUnique
  have hRestricted := Model2.isDoubleNullSolution_mono hSol hSD hS
  have hMapped : IsDoubleNullSolution 2 Λ T ΩV rV φV := by
    apply (isDoubleNullSolution_reparam_iff chart hr hφ ?_).mpr hRestricted
    intro p hp
    have hv := hNeg p hp
    have hj := background_inverse_power_jacobian n (b0Vchart_neg (n := n) hv)
    have hinv := chart.hg.derivWithin_inv_eq (by decide) (chart.hg.mapsTo hv)
    rw [chart.hg.leftInvOn hv] at hinv
    change ΩV (toUV n p) = Ω p / (derivWithin id univ p.1 *
      derivWithin (b0Vchart n) (Iio 0) p.2)
    rw [hΩ p hp, derivWithin_univ, deriv_id', one_mul, div_eq_mul_inv, ← hinv, hj]
    rfl
  refine ⟨hMapped, ?_⟩
  intro p hp
  have hv := hNeg p hp
  have hReg : ContDiffOn ℝ 1 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hDeriv := hReg.differentiableOn one_ne_zero p (hSD hp)
  have hPart := partials_r_of_reparam chart (by decide) hS (hReg.mono hSD) hr hp
  have hU := Model2.partialU_subset hSD hS hp hDeriv
  have hV := Model2.partialV_subset hSD hS hp hDeriv
  have hj := background_inverse_power_jacobian n (b0Vchart_neg (n := n) hv)
  let J := 2 * (n : ℝ) * |(toUV n p).2| ^ (2 * (n : ℝ) - 1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJ0 : 0 < J := mul_pos (mul_pos (by norm_num) hn0)
    (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hv).ne) _)
  have hOut : partialV T rV (toUV n p) = J * partialV D r p := by
    simpa only [id_eq, hV, hj, toUV, J] using hPart.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [id_eq, derivWithin_univ, deriv_id', one_mul, hU, toUV] using hPart.1
  · rw [hOut]
    simp only [J, toUV, chartVPartial, background_chart_power_weight hn]
  · rw [bondiGamma, Model2.renormLapse, hΩ p hp, hOut]
    change Ω p * J / (J * partialV D r p) = Ω p / partialV D r p
    rw [mul_comm J (partialV D r p), mul_div_mul_right _ _ hJ0.ne']

/-- The first-strip radius bounds and mixed identity at the audited interface. -/
private theorem IIF_R_rows (h_O2_BOOT : Skel.O2_BOOT) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ B > 0, ∀ C₀ > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let X := fun u : ℝ => |u|^(c^2 + 2)
      let Y := fun v : ℝ => |v|^(c^2)
      (∀ p ∈ S,
        0 < partialV D r p ∧ 0 < partialV De re p ∧
        |p.1| / 3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
        γ p * dv p ≤ B * |p.1|^(c^2) ∧
        dv p ≤ B * (X p.1 + Y p.2) ∧ γ p ≤ B * |p.1|^(c^2) / (X p.1 + Y p.2)) →
      (∀ p ∈ S,
        |Real.log (γe p / γ p)| ≤ (2 * C₀) * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ (2 * C₀) * ε * ell p.1) →
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve d Λ u)
        |re p - r p| ≤ B * ε * (r p)^2 * |u| ∧
        |partialU De re p - partialU D r p| ≤ B * ε * r p * |u|) →
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := re ∘ inv
      let δr := fun z => R z - rb z
      ∀ z ∈ T,
        let p := inv z
        let a := γe p / γ p - 1
        let δm' := Real.log (dve p) - Real.log (dv p)
        let mixed := differenceV T n ε (partialU T R) (partialU T rb) z
        |δr z| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| = |partialU T δr z| ∧
        |differenceU T R rb z| ≤ C * θ⁻¹ * ε * |z.1|^(2 - θ) ∧
        |mixed| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 1 - θ) ∧
        mixed = (Λ / 2) * γ p * r p * dv p *
          ((1 + a) * (1 + δr z / r p) * Real.exp δm' - 1) := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hη₀α, hBoot⟩ := h_O2_BOOT n hn Λ hΛ
  refine ⟨η₀,hη₀,hη₀α,?_⟩
  intro η hη θ B hB C₀ hC₀
  obtain ⟨_, _, _, _, _, _, UB, hUB, EB, hEB, hEBcap, _⟩ := hBoot η hη
  obtain ⟨UG, EG, Z, H, L, hUG, _, _, hEG, hEG16, hZ, hH, hL, hGeometry⟩ :=
    firstStrip_actual_slice_geometry hn hΛ
  let a := c ^ 2
  let β := (a + 2) / (2 * (n : ℝ))
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn4]
  have ha : a = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have ha0 : 0 ≤ a := sq_nonneg c
  have ha1 : a ≤ 1 := by rw [ha]; linarith only [show 0 ≤ 1 / (2 * (n : ℝ)) by positivity]
  have hβ : 2 ≤ a + 1 + β := by
    change 2 ≤ a + 1 + (a + 2) / (2 * (n : ℝ))
    rw [show (a + 2) / (2 * (n : ℝ)) =
      (a + 1) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) by ring]
    linarith only [ha, show 0 ≤ (a + 1) / (2 * (n : ℝ)) by positivity]
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hα0 : 0 ≤ α := mul_nonneg ha0 (by positivity : 0 ≤ a + 1)
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hη.2, hη₀α, hα0, hn4])
  obtain ⟨C, hC, hEstimate⟩ := iifR_three_estimates_on_source_slices (by omega : 1 ≤ n)
    (Lambda := Λ) (L := L) (A := B) (M := 2 * C₀)
    (by positivity : 0 ≤ a + 1) ha1 hβ hθ hθ1 hB.le (by positivity) hB.le hH.le hZ.le
  let U := min (1 / 2) (min UG UB)
  let E := min EG EB
  refine ⟨C, hC, U, lt_min (by norm_num) (lt_min hUG hUB), E, lt_min hEG hEB,
    (min_le_right _ _).trans hEBcap, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground _ ε hε d S T D Ω r
    De Ωe re φe hDe hEpsilon γ γe dv dve ell X Y hRows hLogs hTrace inv R δr z hz p lapse m mixed
  have hUG' : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right (1 / 2) _).trans (min_le_left UG UB))).trans huIn.1, huIn.2⟩
  have hεG : ε ≤ EG := hε.2.le.trans ((min_le_left E _).trans (min_le_left _ _))
  have hε16 := hεG.trans hEG16
  have hEarly : uIn < uEps ε := ((bn01_between_iff huIn.2
    (by linarith only [huIn.1, show U ≤ 1 / 2 from min_le_left _ _]) hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  have hEnd := vCurveEps_neg c Λ ε _ hΛ hd (uEps_neg hε.1)
  have hT : T = toUV n '' S := rfl
  have hCommon : T = firstStripCommonDomain n c Λ ε uIn := commonStrip_eq hEnd
  obtain ⟨hUnique, hDense⟩ := firstStripCommonDomain_geometry hn ha hΛ hε.1 hε16 hEarly
  rw [← hCommon] at hUnique hDense
  have hMem (q : ℝ × ℝ) := firstStrip_membership (uIn := uIn) hEnd q
  have hNeg (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 := ((hMem q).mp hq).2.2.trans_lt hEnd
  have hSD : S ⊆ D := by
    intro q hq
    obtain ⟨hu, hlo, hhi⟩ := (hMem q).mp hq
    have hg := hGeometry ε uIn q.1 q.2 hε.1 hεG hUG' hu hlo hhi
    have hqD := (hg.2.2.2.2.2.2.2.2 _ ⟨le_rfl, hg.2.2.2.1⟩).1
    rw [abs_of_neg (b0Vchart_neg (n := n) (hNeg q hq)), neg_neg] at hqD
    obtain ⟨q', hq', hqEq⟩ := hqD
    have hfst := congrArg Prod.fst hqEq
    have hsnd := congrArg Prod.snd hqEq
    have hq'Eq : q' = q := Prod.ext hfst
      ((background_power_chart 2 hn).strictMonoOn.injOn hq'.2.2 (hNeg q hq) hsnd)
    exact hq'Eq ▸ hq'
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBackground).1
  obtain ⟨hBackgroundT, hBackgroundRows⟩ := radiusChart hn hT hUnique hNeg hSD
    (Trans.isDoubleNullSolution_of_le hPaper (by decide) (by decide))
    (ΩV := Ωb) (rV := rb) (φV := φb) (fun _ _ => rfl) (fun _ _ => rfl) (by
      intro q hq
      exact (div_mul_cancel₀ _ (mul_ne_zero (by positivity : (2 * (n : ℝ)) ≠ 0)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) (hNeg q hq)).ne) _).ne')).symm)
  let O := fun q => Ωe (inv q) * (2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1))
  have hInv (q : ℝ × ℝ) (hq : q ∈ S) : inv (toUV n q) = q :=
    Prod.ext rfl ((background_power_chart 2 hn).leftInvOn (hNeg q hq))
  obtain ⟨hEpsilonT, hEpsilonRows⟩ := radiusChart hn hT hUnique hNeg hDe hEpsilon
    (ΩV := O) (rV := R) (φV := φe ∘ inv)
    (fun q hq => congrArg re (hInv q hq)) (fun q hq => congrArg φe (hInv q hq))
    (by intro q hq; simp only [O, hInv q hq])
  have hIndex : RrChainC.firstStripIndex c ε = nEps n ε := by
    unfold RrChainC.firstStripIndex nEps
    rw [cEps, mul_pow, b0Par_c_sq n hn]
  have hOwn (q : ℝ × ℝ) (hq : q ∈ S) :
      vEpsFactor n ε (toUV n q).2 * partialV T R (toUV n q) = dve q := by
    rw [(hEpsilonRows q hq).2.1]
    change vEpsFactor n ε (b0Vchart n q.2) *
      (2 * (n : ℝ) * |q.2| ^ (c ^ 2) * partialV De re q) =
        2 * RrChainC.firstStripIndex c ε * |q.2| ^ (d ^ 2) * partialV De re q
    rw [← mul_assoc, ← background_chart_power_weight hn q.2,
      firstStrip_own_chart_jacobian hn (hNeg q hq), hIndex]
  rw [hT] at hz
  obtain ⟨q, hq, hzEq⟩ := hz
  obtain ⟨hu, hlo, hhi⟩ := (hMem q).mp hq
  let w := |b0Vchart n q.2|
  let b := |b0Vchart n (vCurveEps c Λ ε q.1)|
  obtain ⟨hu0, hu1, hw0, hwb, hb1, hWidthNat, hWidth, hLog, hSlice⟩ :=
    hGeometry ε uIn q.1 q.2 hε.1 hεG hUG' hu hlo hhi
  have hSlicePoint (x : ℝ) (hx : x ∈ Icc w b) :
      let qx := (q.1, b0vOfV n (-x))
      qx ∈ S ∧ toUV n qx = (q.1, -x) := by
    obtain ⟨_, hxRaw, hxChart⟩ := firstStrip_reflected_point hn hlo (hNeg q hq) hx
    exact ⟨(hMem _).mpr ⟨hu, hxRaw.1, hxRaw.2.trans hhi⟩, Prod.ext rfl hxChart⟩
  have hSliceT (x : ℝ) (hx : x ∈ Icc w b) : (q.1, -x) ∈ T := by
    obtain ⟨hxS, hxEq⟩ := hSlicePoint x hx
    rw [hT]
    exact ⟨_, hxS, hxEq⟩
  let q₀ := (q.1, vCurveEps c Λ ε q.1)
  have hq₀ : q₀ ∈ S := (hMem _).mpr ⟨hu, le_rfl, hlo.trans hhi⟩
  have hbEq : toUV n q₀ = (q.1, -b) := Prod.ext rfl (by
    change b0Vchart n q₀.2 = -|b0Vchart n q₀.2|
    rw [abs_of_neg (b0Vchart_neg (hNeg q₀ hq₀)), neg_neg])
  have hzChart : z = (q.1, -w) := hzEq.symm.trans (Prod.ext rfl (by
    change b0Vchart n q.2 = -|b0Vchart n q.2|
    rw [abs_of_neg (b0Vchart_neg (hNeg q hq)), neg_neg]))
  have hTraceAt := hTrace q.1 hu
  rw [← firstStrip_epsilon_curve_eq hd q.1] at hTraceAt
  change |re q₀ - r q₀| ≤ B * ε * (r q₀)^2 * |q.1| ∧
    |partialU De re q₀ - partialU D r q₀| ≤ B * ε * r q₀ * |q.1| at hTraceAt
  have hR0 := (hRows q₀ hq₀).2.2.1
  have hR1 := (hRows q₀ hq₀).2.2.2.1
  have hBε : 0 ≤ B * ε := mul_nonneg hB.le hε.1.le
  have hTraceV : |R (q.1, -b) - rb (q.1, -b)| ≤ B * ε * |q.1| ^ (3 : ℝ) := by
    rw [← hbEq]
    change |re (inv (toUV n q₀)) - r q₀| ≤ _
    rw [hInv q₀ hq₀, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ B * ε * (r q₀)^2 * |q.1| := hTraceAt.1
      _ ≤ B * ε * |q.1|^2 * |q.1| := by
        have hr0 := (by positivity : 0 ≤ |q₀.1| / 3).trans hR0
        gcongr
      _ = _ := by ring
  have hTraceU : |partialU T R (q.1, -b) - partialU T rb (q.1, -b)| ≤
      B * ε * |q.1| ^ (2 : ℝ) := by
    rw [← hbEq, (hEpsilonRows q₀ hq₀).1, (hBackgroundRows q₀ hq₀).1, Real.rpow_two]
    calc
      _ ≤ B * ε * r q₀ * |q.1| := hTraceAt.2
      _ ≤ B * ε * |q.1| * |q.1| := by gcongr
      _ = _ := by ring
  have hEstimateAt := hEstimate T Ωb rb φb O R (φe ∘ inv) ε q.1 w b
    hBackgroundT hEpsilonT hDense hε.1.le (by linarith only [hε16])
    hw0 hwb hb1 hu0 hu1 hSliceT (fun x hx => (hSlice x hx).2.1)
    hWidthNat hWidth hLog hTraceV hTraceU (by
      intro x hx
      let qx := (q.1, b0vOfV n (-x))
      have hxS : qx ∈ S := (hSlicePoint x hx).1
      have hxEq : toUV n qx = (q.1, -x) := (hSlicePoint x hx).2
      obtain ⟨hrPos, hrePos, hrLow, hrHigh, _, hLapse, hRadius, _⟩ := hRows qx hxS
      obtain ⟨hLogGamma, hLogRadius⟩ := hLogs qx hxS
      have hBg := hBackgroundRows qx hxS
      have hEp := hEpsilonRows qx hxS
      have hDx : 0 < x := hw0.trans_le hx.1
      have hv : qx.2 < 0 := hNeg qx hxS
      have hJ : 0 < 2 * (n : ℝ) * |qx.2| ^ a :=
        mul_pos (mul_pos (by norm_num) hn0) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
      have hPos : 0 < dv qx := mul_pos hJ hrPos
      have hBgV : partialV T rb (toUV n qx) = dv qx := hBg.2.1
      have hBgG : bondiGamma T Ωb rb (toUV n qx) = γ qx := hBg.2.2
      have hPower : |qx.2| ^ a = x ^ (2 * n - 1) := by
        have h := (background_chart_power_weight hn qx.2).symm.trans
          (background_chart_nat_weights hn hv).2.1.symm
        have hV := congrArg Prod.snd hxEq
        change b0Vchart n qx.2 = -x at hV
        rwa [hV, abs_neg, abs_of_pos hDx] at h
      have hLapseEq : Ωb (toUV n qx) = γ qx * dv qx := by
        rw [← hBgG, ← hBgV, bondiGamma, div_mul_cancel₀ _ (hBgV.symm ▸ hPos).ne']
      rw [← hxEq]
      refine ⟨hrLow, hrHigh, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [hBgV]
      · rw [hEp.2.1]
        exact mul_pos hJ hrePos
      · rw [hBg.2.1, ← hPower]
        exact hRadius
      · rwa [hLapseEq]
      · rw [← show (toUV n qx).2 = -x from congrArg Prod.snd hxEq, hOwn qx hxS, hBg.2.1]
        exact hLogRadius
      · rw [hEp.2.2, hBg.2.2]
        exact hLogGamma)
  have hp : p = q := by
    change inv z = q
    rw [← hzEq, hInv q hq]
  have hrq : rb z = r q := by rw [← hzEq]; rfl
  have hBgV : partialV T rb z = dv q := hzEq ▸ (hBackgroundRows q hq).2.1
  have hBgG : bondiGamma T Ωb rb z = γ q := hzEq ▸ (hBackgroundRows q hq).2.2
  have hEpG : bondiGamma T O R z = γe q := hzEq ▸ (hEpsilonRows q hq).2.2
  have hEpV : vEpsFactor n ε z.2 * partialV T R z = dve q := hzEq ▸ hOwn q hq
  have hEstimateZ := hEstimateAt
  rw [← hzChart] at hEstimateZ
  change |δr z| ≤ _ ∧ _ ∧ _ ∧ _ ∧ _ at hEstimateZ
  dsimp only at hEstimateZ
  rw [hBgV, hBgG, hEpG, hEpV, hrq] at hEstimateZ
  have hzF : z.1 = q.1 := (congrArg Prod.fst hzEq).symm
  simpa only [mixed, lapse, m, hp, hzF, δr, hrq] using hEstimateZ

/-- Graph node IIF-R (II-F-CLOSE §3). The physical background and
prescribed matching estimates supply the coefficients and both curve bounds. -/
theorem IIF_R_of_skel (h_O2_BOOT : Skel.O2_BOOT) : Skel.IIF_R := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hηBound,HC⟩ := IIF_R_rows h_O2_BOOT n hn Λ hΛ
  let ηmax := min η₀ 1
  refine ⟨ηmax,lt_min hη₀ one_pos,(min_le_left _ _).trans hηBound,?_⟩
  intro η hη θ C₀ hC₀
  obtain ⟨A,hA,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨M,hM,UM,hUM,EM,hEM,HM⟩ := firstStrip_c1MatchingAndAnchor hn hΛ
    ⟨hη.1,hη.2.trans (min_le_right _ _)⟩
  obtain ⟨Us,hUs,Es,hEs,geometry⟩ := firstStrip_prescribedGeometry_slope hn hΛ
  let B := max A M
  have hAB : A ≤ B := le_max_left _ _
  have hMB : M ≤ B := le_max_right _ _
  obtain ⟨C,hC,UC,hUC,EC,hEC,hlim,H⟩ := HC η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩
    B (hA.trans_le hAB) C₀ hC₀
  let U := min UC (min UA (min UM Us))
  let E := min EC (min EA (min EM Es))
  refine ⟨C,hC,U,lt_min hUC (lt_min hUA (lt_min hUM hUs)),
    E,lt_min hEC (lt_min hEA (lt_min hEM hEs)),
    (min_le_left _ _).trans hlim,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hc ε he d S T D Ω r φ De Ωe re φe
    hSD hID hse hce htr γ γe dv dve ell hlogs inv R δr
  have cone {a : ℝ} (h : U ≤ a) : uIn ∈ Ico (-a) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {a : ℝ} (h : E ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  let I := regionIEps uIn (uEps ε) c Λ ε
  obtain ⟨_,_,hMixed,hCenter,hCurve,hpos⟩ :=
    (geometry uIn (cone (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hs hc ε
      (cut (by simp [E,min_le_iff]))).2 De Ωe re φe hSD hID hse hce htr
  have hb := HA uIn (cone (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hs hc ε
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (by simp [E,min_le_iff])⟩
  have hm := (HM uIn (cone (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) (I ∪ S) Ωe re φe subset_union_left hMixed hCenter htr).1
  have h := H uIn (cone (min_le_left _ _)) V₀ hV₀ Ωb rb φb hs hc ε (cut (min_le_left _ _))
    De Ωe re φe hSD (LocRi191.gtContU_solution_two hse)
    (fun p hp => by
      obtain ⟨_,hv,hrlo,hrhi,hu,_,hdv,hprod,hγ,_,_⟩ := hb p hp
      exact ⟨hv,hpos p hp,hrlo,hrhi,hu,hprod.trans (by gcongr),hdv.trans (by gcongr),
        hγ.trans (by gcongr)⟩)
    hlogs (fun u hu' => by
      obtain ⟨h₁,h₂,_⟩ := hm u hu'
      rw [Model2.partialU_subset (union_subset hID hSD) hMixed.2.1 (Or.inl (hCurve u hu'))
        (hse.2.2.2.1.differentiableOn (by norm_num) _ (hID (hCurve u hu')))] at h₂
      have enlarge {z w : ℝ} (hz : |z| ≤ M*w) : |z| ≤ B*w :=
        hz.trans (mul_le_mul_of_nonneg_right hMB
          (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz) hM))
      exact ⟨by simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₁),
        by simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₂)⟩)
  exact h

end CriticalCollapse.Cond
