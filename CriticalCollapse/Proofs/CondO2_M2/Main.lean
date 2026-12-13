module

public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.CondO2_M2.Average
public import CriticalCollapse.Proofs.CondO2_M2.Chart
public import CriticalCollapse.Proofs.CondO2_M2.Radial
import CriticalCollapse.Proofs.CondO2_M2.Segments
import CriticalCollapse.Proofs.O2Chain.RadiusSource
import CriticalCollapse.Proofs.O2Chain.RadiusProduct
import CriticalCollapse.Proofs.O2Chain.SaturatedSuppression
import CriticalCollapse.Proofs.MiscBGB.FirstStripMatchingSummability

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom NCData O2Chain DoubleNull
open O2M2

/-- RR-O2 §5 on the closed first strip. The two exact transports give a uniform
bound for the log slope increment after subtracting the matching slope. The
matching envelope gives the observation-scale bound on power-separated
characteristics. The two absolute A4 bounds hold throughout the strip. -/
theorem o2M2_closedStrip_bounds (h_O2_ID : Skel.O2_ID) (h_O2_MJ : Skel.O2_MJ) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ B : ℝ, 0 < B →
    let c := b0c n
    let α := alphaC c
    let κ := (2 - α) / 2
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ CJ : ℝ, 0 < CJ →
    ∃ C > 0,
    ∀ M3 M4 : ℝ, 0 ≤ M3 → 0 ≤ M4 →
    ∃ U > 0, ∃ E > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let d := NCData.cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      ∀ T : Set (ℝ × ℝ), IsBPast S T →
      (∀ u ∈ Icc uIn (uEps ε), (u, vCurve d Λ u) ∈ T) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c ^ 2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let X := fun u : ℝ => |u| ^ (c ^ 2 + 2)
      let Y := fun v : ℝ => |v| ^ (c ^ 2)
      let vc := vCurve d Λ
      let uc := uCurve d Λ
      let J := fun p : ℝ × ℝ => printedJ D Ω r φ c d Λ p.1 p.2
      let Je := fun p : ℝ × ℝ => printedJ De Ωe re φe d d Λ p.1 p.2
      let g := fun s : ℝ => γ (s, vc s)
      let ge := fun s : ℝ => γe (s, vc s)
      let q := fun s : ℝ => |Λ| / 4 * |s| * g s
      let qe := fun s : ℝ => |Λ| / 4 * |s| * ge s
      let Q := fun p : ℝ × ℝ => ∫ s in p.1..uc p.2, q s
      let Qe := fun p : ℝ × ℝ => ∫ s in p.1..uc p.2, qe s
      let F := fun p : ℝ × ℝ => Real.exp (J p - Q p)
      let Fe := fun p : ℝ × ℝ => Real.exp (Je p - Qe p)
      (∀ p ∈ T,
        0 < partialV D r p ∧ 0 < partialV De re p ∧
        dv p ∈ Icc (B⁻¹ * (X p.1 + Y p.2)) (B * (X p.1 + Y p.2)) ∧
        γ p ≤ B * |p.1| ^ (-(2 : ℝ)) ∧
        |Real.log (γe p / γ p)| ≤ M3 * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ M4 * ε * ell p.1) →
      (∀ u ∈ Icc uIn (uEps ε),
        g u ∈ Icc (B⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))))
          (B * |u| ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
        partialV D r (u, vc u) ∈ Icc (1 / 4 : ℝ) 1 ∧
        |r (u, vc u) - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + X u) ∧
        |re (u, vc u) - r (u, vc u)| ≤ B * ε * |u| ^ (3 : ℕ) ∧
        |Real.log (ge u / g u)| ≤ B * ε * ell u ∧
        |Real.log (partialV De re (u, vc u)) - Real.log (partialV D r (u, vc u))| ≤
          B * ε * ell u) →
      (∀ p ∈ T, |J p| + |Q p| ≤ B * |p.1| ^ (2 - α)) →
      (∀ p ∈ T,
        |Je p - J p| ≤ CJ * ε * |p.1| ^ κ ∧
        |Real.log (Fe p / F p)| ≤ CJ * ε * |p.1| ^ κ) →
      let k := c ^ 2 * (d ^ 2 + 2)
      let ke := d ^ 2 * (d ^ 2 + 2)
      let L := fun v : ℝ => ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)
      let w := fun s v : ℝ => q s * |s| ^ k / F (s, v)
      let we := fun s v : ℝ => qe s * |s| ^ ke / Fe (s, v)
      let x := fun p : ℝ × ℝ => |uc p.2| ^ (-k) * (∫ s in p.1..uc p.2, w s p.2)
      let xe := fun p : ℝ × ℝ => |uc p.2| ^ (-ke) * (∫ s in p.1..uc p.2, we s p.2)
      let rho := fun p : ℝ × ℝ =>
        if p.1 < uc p.2 then
          Real.log ((∫ s in p.1..uc p.2, we s p.2) / (∫ s in p.1..uc p.2, w s p.2)) +
            (d ^ 2 - c ^ 2) * Real.log (NCData.curveCoeffEps c Λ ε)
        else Real.log (qe (uc p.2) / q (uc p.2)) + L p.2
      ∀ p ∈ T,
        let δm' := Real.log (dve p) - Real.log (dv p)
        let V := b0Vchart n p.2
        let b := uc p.2
        let δC := Real.log (partialV De re (b, p.2)) - Real.log (partialV D r (b, p.2))
        xe p = x p * Real.exp (-L p.2 + rho p) ∧
        |rho p| ≤ C * ε * ell p.1 ∧
        L p.2 + Real.log ((1 + xe p) / (1 + x p)) =
          rho p + Real.log ((x p + Real.exp (L p.2 - rho p)) / (1 + x p)) ∧
        |δm' - δC| ≤ C * ε * ell p.1 ∧
        |δm'| ≤ C * ε * ell p.1 + B * ε * ell b ∧
        (|p.1| ^ (4 : ℝ) ≤ |b| → |δm'| ≤ C * ε * ell p.1) ∧
        C * ε * ell p.1 ≤ C * θ⁻¹ * ε * |p.1| ^ (-θ) ∧
        |dve p - dv p| ≤ C * ε *
          (|V| ^ (2 * (n : ℝ) - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)) ∧
        |NCData.differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε
          (fun z => re (z.1, b0vOfV n z.2)) rb (toUV n p)| ≤
            C * ε * (|V| ^ (2 * (n : ℝ) - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)) := by
  intro n hn Λ hΛ B hB c α κ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
    change b0c n ^ 2 = _
    rw [b0c_sq_eq n hn]
    field_simp
  have hgap := o2J2_positiveGap n hn c hc
  have hχ : 0 < c ^ 2 := by linarith only [hgap.1]
  have hgapα : 0 < 2 - α := hgap.2.2
  obtain ⟨ηID, hηID, _, hIdAt⟩ := h_O2_ID n hn Λ hΛ
  obtain ⟨Ui, hUi, Ei, hEi, _, _, hID⟩ := hIdAt ηID ⟨hηID, le_rfl⟩
  obtain ⟨η₀, hη₀, hη₀cap, _⟩ := h_O2_MJ n hn Λ hΛ B hB 0 le_rfl
  obtain ⟨Ug, hUg, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let rate := |Λ| / 4
  have hRate : 0 < rate := div_pos (abs_pos.mpr hΛ.ne) (by norm_num)
  obtain ⟨Us, hUs, Cs, hCs, hsupp⟩ :=
    o2A3_curveIntegralSuppression n hn c Λ rate B B hΛ hc hRate hB
  refine ⟨η₀, hη₀, hη₀cap, ?_⟩
  intro η hη θ CJ hCJ
  have hη1 : η ≤ 1 := by
    have hα : 0 ≤ α := by change 0 ≤ c ^ 2 * (c ^ 2 + 1); positivity
    linarith only [hη.2, hη₀cap, hα]
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθ1 : θ ≤ 1 := by
    change η / (40 * (n : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 40 * (n : ℝ))).mpr
    linarith only [hη1, hnR]
  let Tlog := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  have hTlog : 0 ≤ Tlog := by
    dsimp [Tlog]
    positivity
  let CI := 2 * Tlog
  have hCI : 0 ≤ CI := by dsimp only [CI]; positivity
  let N := 1 + Tlog + 3 * Real.log 2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let Dlog := 6 + B + CJ
  let m := rate * B⁻¹ * Real.exp (-B)
  let M := rate * B * Real.exp B
  let A := Real.exp (2 * (Dlog * N)) * Dlog * (1 + M / m / (1 + c ^ 2 + 1))
  have hm : 0 < m := mul_pos (mul_pos hRate (inv_pos.mpr hB)) (Real.exp_pos _)
  have hM : 0 < M := mul_pos (mul_pos hRate hB) (Real.exp_pos _)
  have hDlog : 0 < Dlog := by dsimp only [Dlog]; linarith only [hB, hCJ]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Crho := A + CI + B + 2 * (Tlog + 3)
  have hCrho : 0 < Crho := by dsimp [Crho, A, Dlog, M, m]; positivity
  let Slog := (2 + Crho) * N
  have hSlog : 0 ≤ Slog := by dsimp [Slog]; positivity
  let Cbrace := Crho + Real.exp (2 * Slog) * (8 * Cs + Crho)
  have hCbrace : 0 < Cbrace := by dsimp [Cbrace]; positivity
  let Crest := 4 * (n : ℝ) + 1 + Cbrace
  have hCrest : 0 < Crest := by dsimp [Crest]; positivity
  let Clog := Crest + 4 * B
  have hClog : 0 < Clog := by dsimp [Clog]; positivity
  let C := Crho + Clog + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCρ : Crho ≤ C := by dsimp [C]; linarith only [hClog]
  have hCL : Clog ≤ C := by dsimp [C]; linarith only [hCrho]
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [hCrho, hClog]
  have hCRest : Crest ≤ C := by dsimp only [Clog] at hCL; linarith only [hCL, hB]
  refine ⟨C, hC, ?_⟩
  -- Shrink the initial-cone cutoff to absorb the bootstrap-dependent residual.
  intro M3 M4 hM3 hM4
  obtain ⟨Ur, hUr, R, hR, hRadius⟩ := o2Mj_radiusSource n hn c Λ M4 B hΛ hc hM4 hB.le
  let Aprod := max B R
  have hAprod : 0 < Aprod := hB.trans_le (le_max_left _ _)
  let β := 1 + c ^ 2 - (1 / 2 : ℝ)
  have hβ : 0 < β := by dsimp [β]; linarith only [hχ]
  let Cres := |Λ| / 2 * Real.exp (M3 * N) *
    (M3 * Aprod ^ 2 * (1 / 2 : ℝ)⁻¹ + Aprod * (2 * R))
  have hCres : 0 ≤ Cres := by dsimp [Cres]; positivity
  obtain ⟨Ua, hUa, _, habsorb⟩ :=
    MiscBGB.firstStrip_J_difference_absorb (C := 0) (k := 0) (B := Cres / β)
      (by positivity) hβ
  obtain ⟨U4, hU4, hA4⟩ := firstStrip_a4_of_bootstrap hn hΛ hη.1 hη1 hM4 hB.le
  let U' := min Ug (min Ur (min Us (min Ua U4)))
  have hUgU : U' ≤ Ug := min_le_left _ _
  have hUrU : U' ≤ Ur := (min_le_right _ _).trans (min_le_left _ _)
  have hUsU : U' ≤ Us := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUaU : U' ≤ Ua := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUU4 : U' ≤ U4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let U := min Ui U'
  let E := min Ei (1 / 16)
  have hU : 0 < U := lt_min hUi (lt_min hUg (lt_min hUr (lt_min hUs (lt_min hUa hU4))))
  refine ⟨U, hU, E, lt_min hEi (by norm_num), ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hBsol hCenter ε hε d S D Ω r φ
    De Ωe re φe hSub hEsol T hPast hCurve γ γe dv dve ellU X Y vc uc J Je g ge q qe Q Qe F Fe
    hPoint hData hJQ hF k ke L w we x xe rho p hp δm V b δC
  have huI : uIn ∈ Ico (-Ui) 0 := ⟨(neg_le_neg (min_le_left Ui U')).trans huIn.1, huIn.2⟩
  have hu' : uIn ∈ Ico (-U') 0 := ⟨(neg_le_neg (min_le_right Ui U')).trans huIn.1, huIn.2⟩
  have hεI : ε ∈ Ioo 0 (min Ei (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_left Ei _))⟩
  have hε16 : ε ∈ Ioo 0 (min (1 / 16) (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_right Ei _))⟩
  have hεhalf : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1,
    (hε16.2.trans_le ((min_le_left _ _).trans (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2))).le⟩
  have he0 : 0 ≤ ε := hε.1.le
  have he1 : ε ≤ 1 := hεhalf.2.trans (by norm_num)
  have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUgU).trans hu'.1, hu'.2⟩
  have huS : uIn ∈ Ico (-Us) 0 := ⟨(neg_le_neg hUsU).trans hu'.1, hu'.2⟩
  have hdEq : d = (1 - ε) * c := rfl
  have hd2 : d ^ 2 = (1 - ε) ^ 2 * c ^ 2 := by rw [hdEq, mul_pow]
  have hd0 : 0 < d ^ 2 := by
    rw [hd2]
    exact mul_pos (sq_pos_of_pos (by linarith only [hεhalf.2])) hχ
  have hdle : d ^ 2 ≤ c ^ 2 := by
    rw [hd2]
    have he : (1 - ε) ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hε.1.le (show 0 ≤ 2 - ε by linarith only [he1])]
    simpa using mul_le_mul_of_nonneg_right he hχ.le
  have hd1 := hdle.trans hgap.2.1.le
  have hsqdiff : c ^ 2 - d ^ 2 = ε * (2 - ε) * c ^ 2 := o2Id_parameterDifference c ε
  have hdiff : |(d ^ 2 - c ^ 2) * (d ^ 2 + 2)| ≤ 6 * ε := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hdle),
      abs_of_nonneg (by positivity : 0 ≤ d ^ 2 + 2), neg_sub, hsqdiff]
    calc
      _ ≤ (ε * 2 * 1) * 3 := by gcongr <;> linarith only [hεhalf.1, hεhalf.2, hgap.2.1, hd0, hd1]
      _ = _ := by ring
  have hp' := sourceStrip hε.1 (hPast.1 hp)
  have hgeomP := hgeom uIn huG ε hεhalf p hp'
  have hu0 := hp'.2.1
  have hv0 := hgeomP.2.1
  have hb0 : b < 0 := by
    change uCurve d Λ p.2 < 0
    rw [Riid288.uCurve_eq hd0 hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos d hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _))
  have hpvc : vc p.1 ≤ p.2 := hp'.2.2.1
  have hub : p.1 ≤ b := (o2Mj_curveOrder hd0 hΛ hu0 hv0).mp hpvc
  have hbcurve : vc b = p.2 := Riid288.vCurve_uCurve hd0 hΛ hv0
  have hRpast : characteristicRegion d Λ p.1 p.2 ⊆ T :=
    segmentInPast rfl hd0 hΛ hε.1 hPast hp
  have hhor (s : ℝ) (hs : s ∈ Icc p.1 b) : (s, p.2) ∈ T :=
    hRpast ⟨hs.1, hs.2, (o2Mj_curveOrder hd0 hΛ (hs.2.trans_lt hb0) hv0).mpr hs.2, le_rfl⟩
  have hbT : (b, p.2) ∈ T := hhor b ⟨hub, le_rfl⟩
  have hgeomB := hgeom uIn huG ε hεhalf (b, p.2) (sourceStrip hε.1 (hPast.1 hbT))
  have hSD : S ⊆ D := by
    intro w hw
    have hw' := sourceStrip hε.1 hw
    have hg' := hgeom uIn huG ε hεhalf w hw'
    exact ⟨hw'.1, by simpa only [abs_of_neg hw'.2.1, abs_of_neg hg'.2.1, neg_le_neg_iff]
      using hg'.2.2.1, hg'.2.1⟩
  have hS0 : T ⊆ D := hPast.1.trans hSD
  have hE0 : T ⊆ De := hPast.1.trans hSub
  have hBg := GtMisc.gt19_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hBsol).1
  have hγpos (w : ℝ × ℝ) (hw : w ∈ T) : 0 < γ w := by
    exact div_pos (hBg.2.2.2.2.2.1 w (hS0 hw)) (hPoint w hw).1
  have hγepos (w : ℝ × ℝ) (hw : w ∈ T) : 0 < γe w := by
    exact div_pos (hEsol.2.2.2.2.2.1 w (hE0 hw)) (hPoint w hw).2.1
  obtain ⟨hgc, hJc, hQc⟩ := segmentContinuity (c := c) hBg hd0 hΛ hu0 hv0
    hpvc (hRpast.trans hS0) (fun w hw => (hPoint w (hRpast hw)).1)
  obtain ⟨hgec, hJec, hQec⟩ := segmentContinuity (c := d) hEsol hd0 hΛ hu0 hv0
    hpvc (hRpast.trans hE0) (fun w hw => (hPoint w (hRpast hw)).2.1)
  let a := |b|
  let t := |p.1|
  let y := |p.2|
  have ha : 0 < a := abs_pos.mpr hb0.ne
  have hx : 0 < t := abs_pos.mpr hu0.ne
  have hy : 0 < y := abs_pos.mpr hv0.ne
  have hax : a ≤ t := by dsimp [a, t]; rwa [abs_of_neg hb0, abs_of_neg hu0, neg_le_neg_iff]
  have hx1 : t ≤ 1 := hgeomP.2.2.2
  have hya : y ≤ a := hgeomB.2.2.1
  have hy1 : y ≤ 1 := hgeomP.2.2.1.trans hx1
  have hcap : ε * ell y ≤ N :=
    o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc hε.1 hεhalf.2 hv0 hp'.2.2.2
  have hcapA : ε * ell a ≤ N :=
    (mul_le_mul_of_nonneg_left (ell_antitone hy hya) hε.1.le).trans hcap
  have hcapT : ε * ell t ≤ N :=
    (mul_le_mul_of_nonneg_left (ell_antitone hy hgeomP.2.2.1) hε.1.le).trans hcap
  -- Reflect the incoming interval so the weighted average uses positive radii.
  let gPos := fun s => g (-s)
  let gePos := fun s => ge (-s)
  let JPos := fun s => J (-s, p.2)
  let JePos := fun s => Je (-s, p.2)
  let QPos := fun s => Q (-s, p.2)
  let QePos := fun s => Qe (-s, p.2)
  have hmap : MapsTo (fun s : ℝ => -s) (Icc a t) (Icc p.1 b) := by
    intro s hs
    have hslo : -b ≤ s := by simpa only [a, abs_of_neg hb0] using hs.1
    have hshi : s ≤ -p.1 := by simpa only [t, abs_of_neg hu0] using hs.2
    exact ⟨by linarith only [hshi], by linarith only [hslo]⟩
  have hcneg : ContinuousOn (fun s : ℝ => -s) (Icc a t) := continuous_neg.continuousOn
  have hDataPos (s : ℝ) (hs : s ∈ Icc a t) :
      gPos s ∈ Icc (B⁻¹ * s ^ (-(c ^ 2 * (d ^ 2 + 1)))) (B * s ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
      0 < gePos s ∧ |Real.log (gePos s / gPos s)| ≤ B * ε * ell s := by
    have hs' : -s ∈ Icc uIn (uEps ε) :=
      ⟨hp'.1.trans (hmap hs).1, (hmap hs).2.trans hgeomB.1.2⟩
    have h := hData (-s) hs'
    have hs0 := ha.trans_le hs.1
    exact ⟨by simpa only [abs_neg, abs_of_pos hs0] using h.1,
      hγepos _ (hCurve _ hs'), by simpa only [ellU, ell, abs_neg, abs_of_pos hs0] using h.2.2.2.2.1⟩
  have hJQPos (s : ℝ) (hs : s ∈ Icc a t) : |JPos s| + |QPos s| ≤ B := by
    have hs0 := ha.trans_le hs.1
    have hh := hJQ (-s, p.2) (hhor _ (hmap hs))
    simp only [abs_neg, abs_of_pos hs0] at hh
    have hpwr := Real.rpow_le_one hs0.le (hs.2.trans hx1) hgapα.le
    exact hh.trans (mul_le_of_le_one_right hB.le hpwr)
  have hFPos (s : ℝ) (hs : s ∈ Icc a t) :
      |(JePos s - QePos s) - (JPos s - QPos s)| ≤ CJ * ε := by
    have hs0 := ha.trans_le hs.1
    have hh := (hF (-s, p.2) (hhor _ (hmap hs))).2
    change |Real.log (Real.exp (JePos s - QePos s) / Real.exp (JPos s - QPos s))| ≤
      CJ * ε * |-s| ^ κ at hh
    rw [← Real.exp_sub, Real.log_exp, abs_neg, abs_of_pos hs0] at hh
    have hκ : 0 ≤ κ := div_nonneg hgapα.le (by norm_num)
    have hpwr := Real.rpow_le_one hs0.le (hs.2.trans hx1) hκ
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg hCJ.le hε.1.le) hpwr)
  have hW := sourceAverage ha hax hx1 hχ.le hRate hB hCJ.le hN hε.1.le hcapA hdiff
    (hgc.comp hcneg hmap) (hgec.comp hcneg hmap) (hJc.comp hcneg hmap) (hQc.comp hcneg hmap)
    (hJec.comp hcneg hmap) (hQec.comp hcneg hmap) hDataPos hJQPos hFPos
  let W := ∫ s in p.1..b, w s p.2
  let We := ∫ s in p.1..b, we s p.2
  have hReflect (G J' Q' : ℝ → ℝ) (k' : ℝ) :
      (∫ s in p.1..b, rate * |s| * G s * |s| ^ k' / Real.exp (J' s - Q' s)) =
        ∫ s in a..t, rate * s * G (-s) * s ^ k' / Real.exp (J' (-s) - Q' (-s)) := by
    rw [reflectIntegral hu0 hb0]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hax]
    intro s hs
    dsimp only
    rw [abs_neg, abs_of_pos (ha.trans_le hs.1)]
  have hwEq : W = ∫ s in a..t, rate * s * gPos s * s ^ k / Real.exp (JPos s - QPos s) :=
    hReflect g (fun s => J (s, p.2)) (fun s => Q (s, p.2)) k
  have hweEq : We = ∫ s in a..t, rate * s * gePos s * s ^ ke / Real.exp (JePos s - QePos s) :=
    hReflect ge (fun s => Je (s, p.2)) (fun s => Qe (s, p.2)) ke
  have hW0 : 0 ≤ W := hwEq ▸ hW.1
  have hx0 : 0 ≤ x p := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hW0
  let K := Riid288.curveK d Λ
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hKlog : |Real.log K| ≤ Tlog :=
    o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hεhalf.2
  have hyCurve : y = K * a ^ (d ^ 2 + 2) := by
    change |p.2| = K * |b| ^ (d ^ 2 + 2)
    rw [← hbcurve]
    change |vCurve d Λ b| = K * |b| ^ (d ^ 2 + 2)
    rw [Riid288.vCurve_eq hd0, abs_neg, abs_of_nonneg (by positivity)]
  have hLscale : ε * (2 - ε) * c ^ 2 ≤ 2 * ε := by
    calc
      _ ≤ (ε * (2 - ε)) * 1 :=
        mul_le_mul_of_nonneg_left hgap.2.1.le (mul_nonneg hε.1.le (by linarith only [he1]))
      _ ≤ _ := by nlinarith only [sq_nonneg ε]
  have hShift : |(d ^ 2 - c ^ 2) * Real.log K| ≤ CI * ε := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hdle), neg_sub, hsqdiff]
    calc
      _ ≤ (2 * ε) * Tlog := mul_le_mul hLscale hKlog (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [CI]; ring
  have hL0 : 0 ≤ L p.2 := o2Id_logLoss_nonneg c ε p.2 he0 (by linarith only [he1]) hy hy1
  have hLbound : L p.2 ≤ 2 * ε * ell y := by
    have hl := Real.log_nonneg ((one_le_div hy).2 hy1)
    exact (mul_le_mul_of_nonneg_right hLscale hl).trans
      (by unfold ell; nlinarith only [hε.1])
  -- At the matching endpoint both integrals vanish.
  have hRho : xe p = x p * Real.exp (-L p.2 + rho p) ∧
      |rho p| ≤ Crho * ε * ell t := by
    by_cases hlt : p.1 < b
    · have hat : a < t := by
        dsimp [a, t]
        rwa [abs_of_neg hb0, abs_of_neg hu0, neg_lt_neg_iff]
      have hh := hW.2.2 hat
      have hWP : 0 < W := hwEq ▸ hh.1
      have hWeP : 0 < We := hweEq ▸ hh.2.1
      have hlog : |Real.log (We / W)| ≤ A * ε * ell t := by
        rw [hwEq, hweEq]
        exact hh.2.2
      have hrho : rho p = Real.log (We / W) + (d ^ 2 - c ^ 2) * Real.log K :=
        ite_eq_left hlt
      constructor
      · rw [hrho]
        exact sourceRatio_of_matchingPower ha hK hd2 hyCurve hWP hWeP
      · rw [hrho]
        refine (abs_add_le _ _).trans (add_le_add hlog hShift) |>.trans ?_
        have h1 := one_le_ell hx hx1
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCI hε.1.le)
        have h3 : 0 ≤ (B + 2 * (Tlog + 3)) * ε * ell t :=
          mul_nonneg (by positivity) (zero_le_one.trans h1)
        dsimp [Crho]
        nlinarith only [h2, h3]
    · have heb : p.1 = b := le_antisymm hub (le_of_not_gt hlt)
      have hxz : x p = 0 := by
        change a ^ (-k) * (∫ s in p.1..b, w s p.2) = 0
        rw [heb, intervalIntegral.integral_same, mul_zero]
      have hxez : xe p = 0 := by
        change a ^ (-ke) * (∫ s in p.1..b, we s p.2) = 0
        rw [heb, intervalIntegral.integral_same, mul_zero]
      refine ⟨by rw [hxz, hxez, zero_mul], ?_⟩
      have hrat : qe b / q b = ge b / g b := by
        change (rate * |b| * ge b) / (rate * |b| * g b) = _
        rw [mul_div_mul_left _ _ (mul_pos hRate ha).ne']
      have hbI : b ∈ Icc uIn (uEps ε) := ⟨hp'.1.trans hub, hgeomB.1.2⟩
      have htrace : |Real.log (qe b / q b)| ≤ B * ε * ell t := by
        rw [hrat]
        simpa only [ellU, ell, t, heb] using (hData b hbI).2.2.2.2.1
      have hyEq : y = K * t ^ (d ^ 2 + 2) := by
        have hEq : t = a := congrArg abs heb
        rw [hEq]
        exact hyCurve
      have hl : Real.log (1 / y) ≤ (Tlog + 3) * ell t := by
        have heq : Real.log (1 / y) = -Real.log K + (d ^ 2 + 2) * Real.log (1 / t) := by
          rw [hyEq]
          simp only [one_div, Real.log_inv,
            Real.log_mul hK.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx]
          ring
        rw [heq]
        have hlog := Real.log_nonneg ((one_le_div hx).2 hx1)
        have hpow := mul_le_mul_of_nonneg_right (show d ^ 2 + 2 ≤ 3 by linarith only [hd1]) hlog
        have hpT := mul_nonneg hTlog hlog
        have hKneg := (neg_le_abs (Real.log K)).trans hKlog
        unfold ell
        nlinarith only [hpow, hpT, hKneg, hTlog]
      have hLb : L p.2 ≤ 2 * (Tlog + 3) * ε * ell t := by
        have h := mul_le_mul_of_nonneg_right hLscale (Real.log_nonneg ((one_le_div hy).2 hy1))
        have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * ε by positivity)
        change ε * (2 - ε) * c ^ 2 * Real.log (1 / y) ≤ _
        nlinarith only [h, h']
      rw [show rho p = Real.log (qe b / q b) + L p.2 from ite_eq_right hlt]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hL0]
      have hextra : 0 ≤ (A + CI) * ε * ell t :=
        mul_nonneg (mul_nonneg (add_nonneg hA hCI) he0) (zero_le_one.trans (one_le_ell hx hx1))
      dsimp [Crho]
      nlinarith only [htrace, hLb, hextra]
  have hxe0 : 0 ≤ xe p := hRho.1.symm ▸ mul_nonneg hx0 (Real.exp_pos _).le
  have hsupp' := hsupp uIn huS ε hεhalf p hp' gPos JPos QPos
    (hgc.comp hcneg hmap) (hJc.comp hcneg hmap) (hQc.comp hcneg hmap)
    (fun s hs => (hDataPos s hs).1.1) (fun s hs => (hDataPos s hs).1.2) hJQPos
  have hsupp'' : a ^ k / (a ^ k + W) ≤ Cs * min 1 (y ^ (c ^ 2) / t ^ (c ^ 2 + 2)) := by
    rw [hwEq]
    have hExp (s : ℝ) : (Real.exp (JPos s - QPos s))⁻¹ =
        Real.exp (-JPos s + QPos s) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    simpa only [a, b, uc, k, d, NCData.cEps, t, y, div_eq_mul_inv, hExp] using hsupp'
  have hsuppX : 1 / (1 + x p) ≤ Cs * min 1 (y ^ (c ^ 2) / t ^ (c ^ 2 + 2)) := by
    have heq : 1 / (1 + x p) = a ^ k / (a ^ k + W) := by
      change 1 / (1 + a ^ (-k) * W) = _
      have hpow := Real.rpow_pos_of_pos ha k
      have hsum : 0 < a ^ k + W := add_pos_of_pos_of_nonneg hpow hW0
      rw [Real.rpow_neg ha.le]
      field_simp
    rw [heq]
    exact hsupp''
  have hSrange : |-L p.2 + rho p| ≤ Slog := by
    have h1 := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 2 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hcapT hCrho.le
    have htri := abs_add_le (-L p.2) (rho p)
    rw [abs_neg, abs_of_nonneg hL0] at htri
    dsimp [Slog]
    nlinarith only [h1, h2, htri, hLbound, hRho.2]
  have hBrace : |L p.2 + Real.log ((1 + xe p) / (1 + x p))| ≤ Cbrace * ε * ell t := by
    rw [hRho.1]
    exact o2M2_geometricCancellation t y (c ^ 2) ε (x p) (rho p) Slog Crho Cs
      hx hx1 hy hy1 hχ hgap.2.1.le hε.1.le he1 hx0 hSlog hCs.le hSrange hRho.2 hsuppX
  -- Recover the radius perturbation on outgoing segments before integrating
  -- the lapse-radius residual along the incoming segment.
  let G := fun s => (|Λ| / 2) * γ (s, p.2) * (r (s, p.2) - |s| / 2)
  let Ge := fun s => (|Λ| / 2) * γe (s, p.2) * (re (s, p.2) - |s| / 2)
  let H := ∫ s in p.1..b, G s
  let He := ∫ s in p.1..b, Ge s
  have hRes : |He - H| ≤ ε := by
    have hgcont {D' : Set (ℝ × ℝ)} {O R' Φ : ℝ × ℝ → ℝ}
        (hsol : IsDoubleNullSolution 2 Λ D' O R' Φ)
        (hmem : MapsTo (fun s : ℝ => (s, p.2)) (Icc p.1 b) D')
        (hpos : ∀ s ∈ Icc p.1 b, 0 < partialV D' R' (s, p.2)) :
        ContinuousOn (fun s => (|Λ| / 2) * Model2.renormLapse D' O R' (s, p.2) *
          (R' (s, p.2) - |s| / 2)) (Icc p.1 b) := by
      have hpath : ContinuousOn (fun s : ℝ => (s, p.2)) (Icc p.1 b) := by fun_prop
      have hLapse := (hsol.2.2.1.continuousOn.comp hpath hmem).div
        ((Calc.contDiffOn_partialV (n := 1) hsol.2.1
          (hsol.2.2.2.1.of_le (by norm_num))).continuousOn.comp hpath hmem) (fun z hz => (hpos z hz).ne')
      exact (hLapse.const_mul _).mul ((hsol.2.2.2.1.continuousOn.comp hpath hmem).sub
        (continuousOn_id.abs.div_const _))
    have hGc : ContinuousOn G (Icc p.1 b) :=
      hgcont hBg (fun s hs => hS0 (hhor s hs)) (fun s hs => (hPoint _ (hhor s hs)).1)
    have hGec : ContinuousOn Ge (Icc p.1 b) :=
      hgcont hEsol (fun s hs => hE0 (hhor s hs)) (fun s hs => (hPoint _ (hhor s hs)).2.1)
    have hpoint (s : ℝ) (hs : s ∈ Icc p.1 b) : |Ge s - G s| ≤ Cres * ε * |s| ^ (β - 1) := by
      have hsT := hhor s hs
      have hsource := sourceStrip hε.1 (hPast.1 hsT)
      have hgeometry := hgeom uIn huG ε hεhalf (s, p.2) hsource
      have hsIn : s ∈ Icc uIn (uEps ε) := hgeometry.1
      have hs0 : s < 0 := hs.2.trans_lt hb0
      have hsa := abs_pos.mpr hs0.ne
      have hs1 : |s| ≤ 1 := hgeometry.2.2.2
      have hsegment (v : ℝ) (hv : v ∈ Icc (vc s) p.2) : (s, v) ∈ T :=
        hRpast ⟨hs.1, hs.2, hv.1, hv.2⟩
      have hsu : s ∈ Ico (-Ur) 0 := ⟨(neg_le_neg hUrU).trans (hu'.1.trans hsIn.1), hs0⟩
      have hrow (v : ℝ) (hv : v ∈ Icc (vc s) p.2) :
          0 < partialV D r (s, v) ∧ 0 < partialV De re (s, v) ∧
          partialV D r (s, v) ≤ B * (1 + |s| ^ (c ^ 2 + 2) * |v| ^ (-(c ^ 2))) ∧
          |Real.log (dve (s, v)) - Real.log (dv (s, v))| ≤ M4 * ε * ellU s := by
        have hh := hPoint (s, v) (hsegment v hv)
        have hv0' := abs_pos.mpr (hv.2.trans_lt hv0).ne
        have hpow := Real.rpow_pos_of_pos hv0' (c ^ 2)
        have hdv' := hh.2.2.1.2
        change 2 * (n : ℝ) * |v| ^ (c ^ 2) * partialV D r (s, v) ≤
          B * (|s| ^ (c ^ 2 + 2) + |v| ^ (c ^ 2)) at hdv'
        have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * (n : ℝ) by linarith only [hnR])
          (mul_nonneg hpow.le hh.1.le)
        have hraw : partialV D r (s, v) * |v| ^ (c ^ 2) ≤
            B * (|s| ^ (c ^ 2 + 2) + |v| ^ (c ^ 2)) := by
          nlinarith only [hmul, hdv']
        refine ⟨hh.1, hh.2.1, ?_, hh.2.2.2.2.2⟩
        have hdiv := (le_div_iff₀ hpow).mpr hraw
        rw [Real.rpow_neg hv0'.le]
        convert hdiv using 1
        field_simp
        ring
      obtain ⟨hδr, hr⟩ := hRadius ε hεhalf s hsu p.2 hsIn.2 hsource.2.2.1 hsource.2.2.2
        D De Ω r φ Ωe re φe hBg hEsol
        (fun v hv => ⟨hS0 (hsegment v hv), hE0 (hsegment v hv)⟩) hrow
        (hData s hsIn).2.2.2.1 (hData s hsIn).2.2.1
      have hcapS : ε * ell |s| ≤ N :=
        (mul_le_mul_of_nonneg_left (ell_antitone hy hgeometry.2.2.1) hε.1.le).trans hcap
      have hγlog := (hPoint _ hsT).2.2.2.2.1
      rw [Real.log_div (hγepos _ hsT).ne' (hγpos _ hsT).ne'] at hγlog
      have hδr' : |re (s, p.2) - r (s, p.2)| ≤ 2 * R * ε * |s| ^ (c ^ 2 + 2 - (1 / 2 : ℝ)) := by
        have hloss := o2C2w_logLoss |s| (1 / 2) hsa (by norm_num) (by norm_num)
        have hpow : |s| ^ (c ^ 2 + 2) * |s| ^ (-(1 / 2 : ℝ)) =
            |s| ^ (c ^ 2 + 2 - (1 / 2 : ℝ)) := by
          simp only [sub_eq_add_neg, Real.rpow_add hsa]
        calc
          _ ≤ R * ε * |s| ^ (c ^ 2 + 2) * ((1 / 2 : ℝ)⁻¹ * |s| ^ (-(1 / 2 : ℝ))) :=
            hδr.trans (mul_le_mul_of_nonneg_left hloss (by positivity))
          _ = 2 * R * ε * (|s| ^ (c ^ 2 + 2) * |s| ^ (-(1 / 2 : ℝ))) := by
            rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
            ring
          _ = _ := by rw [hpow]
      have hproduct := o2Mj_radiusProduct |s| (c ^ 2) (1 / 2) ε M3 Aprod (2 * R) N
        (γ (s, p.2)) (γe (s, p.2)) (r (s, p.2)) (re (s, p.2))
        hsa hs1 (by norm_num) (by norm_num) hε.1.le hM3 hAprod.le (by positivity) hN
        (hγpos _ hsT) (hγepos _ hsT) hγlog hcapS
        ((hPoint _ hsT).2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hδr'
      dsimp only [G, Ge]
      rw [show |Λ| / 2 * γe (s, p.2) * (re (s, p.2) - |s| / 2) -
          |Λ| / 2 * γ (s, p.2) * (r (s, p.2) - |s| / 2) =
        (|Λ| / 2) * (γe (s, p.2) * (re (s, p.2) - |s| / 2) -
          γ (s, p.2) * (r (s, p.2) - |s| / 2)) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 2)]
      refine (mul_le_mul_of_nonneg_left hproduct (by positivity)) |>.trans_eq ?_
      rw [show β - 1 = c ^ 2 - 1 / 2 by dsimp [β]; ring]
      dsimp only [Cres]
      ring
    have hi := o2J2_integralBound hub hb0 hβ hCres hε.1.le
      ((hGec.sub hGc).intervalIntegrable_of_Icc hub) hpoint
    have hdif : |He - H| ≤ (Cres / β) * ε * t ^ β := by
      dsimp only [H, He]
      rw [← intervalIntegral.integral_sub (hGec.intervalIntegrable_of_Icc hub)
        (hGc.intervalIntegrable_of_Icc hub)]
      exact (intervalIntegral.abs_integral_le_integral_abs hub).trans (by
        convert hi using 1
        ring)
    have htUa : t ≤ Ua := by
      dsimp only [t]
      rw [abs_of_neg hu0]
      exact (neg_le_neg hp'.1).trans ((neg_le.mp hu'.1).trans hUaU)
    have h := habsorb t ε (He - H) hx htUa hε.1.le
    simpa only [zero_mul, zero_add, Real.rpow_zero, one_mul, mul_one] using
      h (by simpa only [zero_mul, zero_add] using hdif)
  have hTrace : |δC| ≤ B * ε * ell a := by
    have ht := (hData b hgeomB.1).2.2.2.2.2
    rwa [hbcurve] at ht
  have hIDp := hID uIn huI V0 hV0 Ωb rb φb hBsol hCenter ε hεI De Ωe re φe
    hSub hEsol T hPast hCurve (fun z hz => ⟨(hPoint z hz).2.1, (hPoint z hz).1⟩) p hp
  have hRestart : |δm - δC| ≤ Crest * ε * ell t := by
    have hRows := hIDp.2.2.2.2.2.2.2.2.2
    have hP := (hRows D Ω r φ c (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)).2.2.2.2.2
    have hPe := (hRows De Ωe re φe d (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)).2.2.2.2.2
    have hchart : δm = Real.log (RrChainC.firstStripIndex c ε / (n : ℝ)) + L p.2 +
        (Real.log (partialV De re p) - Real.log (partialV D r p)) := hIDp.2.1
    change Real.log (partialV De re p) = _ + He + Real.log (1 + xe p) at hPe
    change Real.log (partialV D r p) = _ + H + Real.log (1 + x p) at hP
    have hnr := (o2C2w_logChartRatio n hn c ε hc he0 he1).2
    have hbound := restartedLog_sub_matching hx0 hxe0 hchart hP hPe hnr hRes hBrace
    have h1 := one_le_ell hx hx1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n : ℝ) * ε by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 he0
    refine hbound.trans ?_
    dsimp only [Crest]
    nlinarith only [h2, h3]
  have hδ (hsep : t ^ (4 : ℝ) ≤ a) : |δm| ≤ Clog * ε * ell t := by
    simpa only [Clog, mul_comm B (4 : ℝ)] using
      restartedLog_bound_of_powerSeparation hx (by norm_num : (1 : ℝ) ≤ 4) hsep hB.le he0
        hRestart hTrace
  have hel : 0 ≤ ell t := zero_le_one.trans (one_le_ell hx hx1)
  have hScale {C' : ℝ} (hC' : C' ≤ C) : C' * ε * ell t ≤ C * ε * ell t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' he0) hel
  have hU4' : uIn ∈ Ico (-U4) 0 := ⟨(neg_le_neg hUU4).trans hu'.1, hu'.2⟩
  obtain ⟨hAbs, hDiff⟩ := hA4 uIn hU4' ε hε16 hSub hEsol hBg p (hPast.1 hp)
    (hPoint p hp).1 (hPoint p hp).2.1 (hPoint p hp).2.2.1.2 (hPoint p hp).2.2.2.2.2
  have hAbsScale : ε * (|V| ^ (2 * (n : ℝ) - 1 - η) + t ^ (c ^ 2 + 2 - η)) ≤
      C * ε * (|V| ^ (2 * (n : ℝ) - 1 - η) + t ^ (c ^ 2 + 2 - η)) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 he0)
        (show 0 ≤ |V| ^ (2 * (n : ℝ) - 1 - η) + t ^ (c ^ 2 + 2 - η) by positivity)
  refine ⟨hRho.1, hRho.2.trans (hScale hCρ), cancellationIdentity hx0 hRho.1,
    hRestart.trans (hScale hCRest), ?_,
    fun hsep => (hδ hsep).trans (hScale hCL), ?_, hAbs.trans hAbsScale, hDiff.trans hAbsScale⟩
  · change |δm| ≤ C * ε * ell t + B * ε * ell a
    exact (restartedLog_endpointBound hRestart hTrace).trans
      (add_le_add (hScale hCRest) le_rfl)
  · calc
      _ ≤ C * ε * (θ⁻¹ * t ^ (-θ)) := mul_le_mul_of_nonneg_left
        (o2C2w_logLoss t θ hx hθ hθ1) (mul_nonneg hC.le he0)
      _ = _ := by ring

end CriticalCollapse.Cond
