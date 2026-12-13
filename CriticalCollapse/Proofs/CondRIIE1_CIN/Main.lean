module

public import CriticalCollapse.Proofs.Skel.RIIE1_CIN
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.CondRIIE1_CIN.Anchor
public import CriticalCollapse.Proofs.CondRIIE1_CIN.Range
public import CriticalCollapse.Proofs.CondRIIE1_CIN.Scalar
public import CriticalCollapse.Proofs.CondRIIE1_CIN.BackgroundJets
public import CriticalCollapse.Proofs.CondRIIE1_CIN.BackgroundPullback
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.RiiEps.RadialValueTransfer
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData BdBondi BondiConv2 Gt36 RiiEps MiscBGB

set_option autoImplicit false

/-- The common-radius error through order two differs by at most `C * ε`
from the background's own jet discrepancy at the paired radius, scaled
by `1 - ε`. The cutoff and coefficient are uniform over the backgrounds
in CIN. -/
theorem RIIE1_CIN_compare_background_jets
    (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ Cr > 0, ∀ Cφ > 0, ∀ C₀ > 0, ∀ CBD > 0,
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1 / 16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ Cbg > 0, ∀ d > 0,
    ∃ εin > 0, εin ≤ min E (eps1 uIn) ∧ ∃ C > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let P₀ := b0P n uIn V₀
      let DB := b0D uIn
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ P₀ Ωb rb φb →
      HasCenterData DB (phiCenterLog c) (paperLapse n Ωb) r φ →
      let J := Icc 0 (rb (uIn, V₀))
      let f := RiiEps.backgroundConeData n uIn V₀ rb φb
      ContDiffOn ℝ 3 f J →
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) →
      (∀ v ∈ Icc (uIn / 2) 0, d ≤ r (uIn, v) ∧ r (uIn, v) ≤ rb (uIn, V₀) - d) →
      (∀ v ∈ Icc (uIn / 2) 0,
        let p := (uIn, b0Vchart n v)
        0 < partialV P₀ rb p ∧ |partialV P₀ φb p| ≤ Cbg) →
      ∀ ε ∈ Ioo 0 εin,
        let S := RrChainC.firstStrip c Λ uIn ε
        let T := EpsChainB.firstStripV n c Λ uIn ε
        let vc := vCurveEps c Λ ε uIn
        let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
        ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
          (∀ p ∈ S, 0 < partialV D rε p) →
        let R := rε ∘ inv
        let Φ := φε ∘ inv
        let P := differenceV T n ε Φ (fun p => (1 - ε) * φb p)
        let Dr := BdBondi.radial DB r
        let Drε := BdBondi.radial D rε
        |φε (uIn, vc) - (1 - ε) * φ (uIn, vc)| ≤
          C₀ * ε * r (uIn, vc) * |uIn|^(1 + α / (2 * c^2) - α - 2 * θ) →
        (∀ V, (uIn, V) ∈ T →
          |R (uIn, V) - rb (uIn, V)| ≤ Cr * θ⁻¹ * ε * |uIn|^(c^2 + 2 - θ) ∧
          |P (uIn, V)| ≤ Cφ * θ⁻¹^2 * ε *
            (|uIn|^(c^2 + 1 - 2 * θ) +
              (1 + Real.log (1 / |V|)) * |V|^((n : ℝ) - 1) * |uIn|^(-(1 / 2 : ℝ)))) →
        (∀ v, (uIn, v) ∈ S → ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φε (uIn, v) - (1 - ε) * (Dr^[j]) φ (uIn, v)| ≤
            CBD * (ε * |uIn|^(-(j : ℝ) - η) +
              ε * |b0Vchart n v| * |uIn|^(-10 : ℝ))) →
        let chart := Gt36.bondiMap rε
        let Jε := BondiConv2.fixedUSlice (chart '' S) uIn
        let fε := fun ρ => φε (Function.invFunOn chart S (uIn, ρ))
        let estimate := ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C * ε
        Jε ⊆ J ∧
          ((∀ v ∈ Ico (uIn / 2) 0, f (r (uIn, v)) = φ (uIn, v)) → estimate) ∧
          (estimate ∨ ∃ W ∈ Ioo 0 V₀, rb (uIn, W) < 0) ∧
        ∀ v, (uIn, v) ∈ S → ∀ i : ℕ, i ≤ 2 →
          let E := iteratedDerivWithin i fε Jε (rε (uIn, v))
          let B := iteratedDerivWithin i f J (r (uIn, v))
          let Bshift := iteratedDerivWithin i f J (rε (uIn, v))
          let paired := (Dr^[i]) φ (uIn, v)
          |(E - Bshift) - (1 - ε) * (paired - B)| ≤ C * ε := by
  intro n hn Λ hΛ c α
  obtain ⟨ηp, hηp, hηpα, _⟩ := h_IIF_PHI n hn Λ hΛ
  obtain ⟨ηr, hηr, _, _⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨η2, hη2, _, _⟩ := h_O2_D2 n hn
  obtain ⟨ηb, hηb, _, _⟩ := h_RIIE1_BD n hn Λ hΛ
  let η₀ := min (min ηp ηr) (min η2 ηb)
  have hη₀ : 0 < η₀ := lt_min (lt_min hηp hηr) (lt_min hη2 hηb)
  have hηcap : η₀ ≤ (2 - α) / 40 := ((min_le_left _ _).trans (min_le_left _ _)).trans hηpα
  refine ⟨η₀, hη₀, hηcap, ?_⟩
  intro η hη θ Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  obtain ⟨Ug, hUg, _, hGeom⟩ := cin_strip_incoming_geometry n hn Λ hΛ
  obtain ⟨Ua, hUa, Ea, hEa, hEa16, hAnchor⟩ := cin_background_anchor_radius n hn Λ hΛ
  obtain ⟨Uc, hUc, _, Ec, hEc, _, hCurve⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min (1 / 2) (min Ug (min Ua Uc))
  let E := min Ea Ec
  have hE : 0 < E := lt_min hEa hEc
  refine ⟨U, lt_min (by norm_num) (lt_min hUg (lt_min hUa hUc)),
    (min_le_left _ _).trans (by norm_num),
    E, hE, (min_le_left _ _).trans hEa16, ?_⟩
  intro u hu Cbg hCbg d hd
  have hUrest : U ≤ min Ug (min Ua Uc) := min_le_right _ _
  have huG : u ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (hUrest.trans (min_le_left _ _))).trans hu.1, hu.2⟩
  have huA : u ∈ Ico (-Ua) 0 :=
    ⟨(neg_le_neg (hUrest.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans hu.1, hu.2⟩
  have huC : |u| ≤ Uc := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1, hUrest.trans ((min_le_right _ _).trans (min_le_right _ _))]
  obtain ⟨Eg, hEg, hEg16, hGeom⟩ := hGeom u huG
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hεu : 0 < eps1 u := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne), abs_of_neg hu.2]
    linarith only [hu.1, show U ≤ 1 / 2 from min_le_left _ _]
  let R := Cr * θ⁻¹ * |u| ^ (c ^ 2 + 2 - θ)
  let A := Cφ * θ⁻¹ ^ 2
  let X := |u| ^ (c ^ 2 + 1 - 2 * θ)
  let Y := |u| ^ (-(1 / 2 : ℝ))
  let M := 4 * (n : ℝ) + 1
  let Z := M * A * (X + Y) + M * Cbg
  let Ctrace := C₀ * |u| * |u| ^ (1 + α / (2 * c ^ 2) - α - 2 * θ)
  let H := |u| ^ (-(1 : ℝ) - η) + |u| ^ (-(2 : ℝ) - η) + |u| ^ (-10 : ℝ)
  let Cpair := Ctrace + 4 * Z + CBD * H
  let εin := min (min E (eps1 u)) (min Eg (d / (R + 1)))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z, M, X, Y]; positivity
  have hCtrace : 0 ≤ Ctrace := by dsimp [Ctrace]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hCpair : 0 ≤ Cpair := by dsimp [Cpair]; positivity
  have hEin : 0 < εin := by dsimp [εin]; positivity
  let C := Cpair + Cbg * R + Cbg
  refine ⟨εin, hEin, min_le_left _ _, C, by dsimp [C]; positivity, ?_⟩
  intro V₀ hV₀ Ωb rb φb P₀ DB r φ hsol hcenter J f hf hfj hmargin hbg ε hε
    S T vc inv D Ωε rε φε hSD hεsol hpos Rε Φ P Dr Drε htrace hIIF hBD chart Jε fε estimate
  have hεG : ε ∈ Ioo 0 Eg := ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεE : ε < E := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 := hεG.2.le.trans (hEg16.trans (by norm_num : (1 : ℝ) / 16 ≤ 1))
  let b := vCurveEps c Λ ε (uEps ε)
  obtain ⟨hEarly, hab, hb, hcontain, hs, ht, hlow, hord⟩ := hGeom ε hεG
  let aV := b0Vchart n vc
  let bV := b0Vchart n b
  have hvc : vc < 0 := hab.trans hb
  have habV : aV < bV := (b0Vchart_lt_iff (by omega) hvc hb).2 hab
  have hbV : bV < 0 := b0Vchart_neg hb
  have hVinv (v : ℝ) (hv : v < 0) : b0vOfV n (b0Vchart n v) = v :=
    background_inverse_chart_center (by omega) hv
  have hp (v : ℝ) (hv : v ∈ Icc vc b) : (u, v) ∈ S := by
    change v ∈ fixedUSlice S u
    rwa [hs]
  have hTD : MapsTo inv T D := by
    rintro z ⟨p, hpS, rfl⟩
    have hv : p.2 < 0 := hpS.2.trans_lt hb
    have hpS' : p ∈ S := ⟨hpS.1, hpS.2⟩
    apply hSD
    simpa only [inv, toUV, hVinv _ hv, Prod.mk.eta] using hpS'
  have hnegT : MapsTo Prod.snd T (Iio (0 : ℝ)) := by
    rintro z ⟨p, hpS, rfl⟩
    exact b0Vchart_neg (hpS.2.trans_lt hb)
  have hPsub : T ⊆ P₀ := by
    rintro z ⟨p, hpS, rfl⟩
    have hpCurve := hCurve ε u p.1 hε.1 (hεE.le.trans (min_le_right _ _)) huC ⟨hpS.1.1, hpS.1.2.1⟩
    have hv : p.2 < 0 := hpS.2.trans_lt hb
    have hu' : p.1 < 0 := hpS.1.2.1.trans_lt (uEps_neg hε.1)
    have huv : p.1 ≤ p.2 := hpCurve.2.2.1.trans hpS.1.2.2.1
    exact ⟨hpS.1.1, hu', (b0Vchart_le_iff (by omega) hu' hv).2 huv,
      (b0Vchart_neg hv).le.trans hV₀.le⟩
  have hΦ : ContDiffOn ℝ 1 Φ T := by
    apply (hεsol.2.2.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).comp _ hTD
    exact contDiffOn_fst.prodMk ((background_power_chart 1 hn).contDiffOn_inv.comp contDiffOn_snd hnegT)
  have hToT : MapsTo (fun V : ℝ => (u, V)) (Icc aV bV) T := by
    intro V hV
    change V ∈ fixedUSlice T u
    rwa [ht]
  have hHalf (V : ℝ) (hV : V ∈ Icc aV bV) : b0vOfV n V ∈ Icc vc b := by
    have hneg : V < 0 := hV.2.trans_lt hbV
    have hb' := b0vOfV_neg (n := n) hneg
    have hchart := b0Vchart_b0vOfV (n := n) (by omega) hneg
    exact ⟨(b0Vchart_le_iff (by omega) hvc hb').1 (hchart ▸ hV.1),
      (b0Vchart_le_iff (by omega) hb' hb).1 (hchart ▸ hV.2)⟩
  have hbgd (V : ℝ) (hV : V ∈ Icc aV bV) : |partialV P₀ φb (u, V)| ≤ Cbg := by
    have h := (hbg _ (hcontain (hHalf V hV))).2
    rw [b0Vchart_b0vOfV (by omega) (hV.2.trans_lt hbV)] at h
    exact h
  have htraceR := hAnchor u huA V₀ hV₀ Ωb rb φb hsol hcenter ε
    ⟨hε.1, hεE.trans_le (min_le_left _ _)⟩ hEarly.le
  have htraceV : |Φ (u, aV) - (1 - ε) * φb (u, aV)| ≤ Ctrace * ε := by
    change |φε (u, b0vOfV n (b0Vchart n vc)) - (1 - ε) * φb (u, b0Vchart n vc)| ≤ _
    rw [hVinv _ hvc]
    refine htrace.trans ?_
    have h := mul_le_mul_of_nonneg_right htraceR
      (mul_nonneg (mul_nonneg hC₀.le hε.1.le)
        (Real.rpow_nonneg (abs_nonneg u) (1 + α / (2 * c ^ 2) - α - 2 * θ)))
    dsimp only [Ctrace, r, Function.comp_apply, toUV]
    nlinarith only [h]
  have hscalar := cin_scalar_error_from_difference hn hlow habV hbV hε.1.le hε1
    hA (show 0 ≤ X by dsimp [X]; positivity) (show 0 ≤ Y by dsimp [Y]; positivity) hCbg.le
    ht hPsub (hToT.mono_right hPsub) hΦ (hsol.2.2.2.2.1.of_le (by norm_num)) htraceV hbgd
    (fun V hV => (hIIF V (hToT hV)).2)
  have hrad (z : ℝ × ℝ) (hz : z ∈ T) (hu' : z.1 = u) :
      |rε (z.1, b0vOfV n z.2) - rb z| ≤ R * ε := by
    obtain ⟨x, V⟩ := z
    change x = u at hu'
    subst x
    have h := (hIIF V hz).1
    simpa only [Rε, inv, Function.comp_apply, R, mul_assoc, mul_comm, mul_left_comm] using h
  have hJE : Jε ⊆ J := cin_radius_range (by omega) hd hR hε.1.le
    (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hb hs hcontain hmargin hrad
  have hmem (v : ℝ) (hv : v ∈ Icc vc b) : r (u, v) ∈ J := by
    obtain ⟨h₁, h₂⟩ := hmargin v (hcontain hv)
    exact ⟨hd.le.trans h₁, h₂.trans (sub_le_self _ hd.le)⟩
  have hEnd : 0 < rb (u, V₀) := by
    have h := hmargin vc (hcontain ⟨le_rfl, hab.le⟩)
    change d ≤ rb (u, b0Vchart n vc) ∧ rb (u, b0Vchart n vc) ≤ rb (u, V₀) - d at h
    linarith only [h.1, h.2, hd]
  have hdefect (v : ℝ) (hvS : (u, v) ∈ S) (i : ℕ) (hi : i ≤ 2) :
      let Ajet := iteratedDerivWithin i fε Jε (rε (u, v))
      let Bjet := iteratedDerivWithin i f J (r (u, v))
      let Bshift := iteratedDerivWithin i f J (rε (u, v))
      let paired := (Dr^[i]) φ (u, v)
      |(Ajet - Bshift) - (1 - ε) * (paired - Bjet)| ≤ C * ε := by
    intro Ajet Bjet Bshift paired
    have hv : v ∈ Icc vc b := by
      change v ∈ fixedUSlice S u at hvS
      rwa [hs] at hvS
    have hmemB := hmem v hv
    have hmemE : rε (u, v) ∈ J := hJE (by
      change rε (u, v) ∈ fixedUSlice (bondiMap rε '' S) u
      rw [fixed_u_bondi_image, hs]
      exact mem_image_of_mem _ hv)
    have hjetsE := cin_perturbed_bondi_jets hab hs hord hSD hεsol.2.1
      (hεsol.2.2.2.1.of_le (by norm_num)) (hεsol.2.2.2.2.1.of_le (by norm_num)) hpos
    have hzT : (u, b0Vchart n v) ∈ T := ⟨(u, v), hp v hv, rfl⟩
    have hvV : b0Vchart n v ∈ Icc aV bV := by
      rw [← ht]
      exact hzT
    have hVabs : |b0Vchart n v| ≤ 1 := by
      rw [abs_of_neg (b0Vchart_neg (hv.2.trans_lt hb))]
      linarith only [hlow, hvV.1]
    have herr := hrad _ hzT rfl
    change |rε (u, b0vOfV n (b0Vchart n v)) - r (u, v)| ≤ R * ε at herr
    rw [hVinv _ (hv.2.trans_lt hb)] at herr
    have hpaired : |iteratedDerivWithin i fε Jε (rε (u, v)) -
        (1 - ε) * (Dr^[i]) φ (u, v)| ≤ Cpair * ε := by
      rw [hjetsE i hi v hv]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [Function.iterate_zero, id_eq]
        have h := hscalar _ hvV
        change |φε (u, b0vOfV n (b0Vchart n v)) - (1 - ε) * φ (u, v)| ≤ _ at h
        rw [hVinv _ (hv.2.trans_lt hb)] at h
        apply h.trans
        exact mul_le_mul_of_nonneg_right (by dsimp [Cpair, Z, M]; nlinarith only [mul_nonneg hCBD.le hH]) hε.1.le
      · have h := hBD v (hp v hv) i hi0 hi
        have hPower : |u| ^ (-(i : ℝ) - η) ≤ |u| ^ (-(1 : ℝ) - η) + |u| ^ (-(2 : ℝ) - η) := by
          interval_cases i <;> norm_num only [Nat.cast_one, Nat.cast_ofNat]
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
        have hw : |u| ^ (-(i : ℝ) - η) + |b0Vchart n v| * |u| ^ (-10 : ℝ) ≤ H := by
          dsimp [H]
          nlinarith only [hPower, mul_le_mul_of_nonneg_right hVabs (show 0 ≤ |u| ^ (-10 : ℝ) by positivity)]
        exact h.trans (by
          have hscaled := mul_le_mul_of_nonneg_left hw (mul_nonneg hCBD.le hε.1.le)
          have hcoeff : CBD * H ≤ Cpair := by dsimp [Cpair]; linarith only [hCtrace, hZ]
          nlinarith only [hscaled, mul_le_mul_of_nonneg_right hcoeff hε.1.le])
    have hshift : |Bjet - Bshift| ≤ Cbg * R * ε := by
      have hh := background_shift hEnd hmemE hmemB hf hfj hi
      rw [abs_sub_comm (r (u, v)) (rε (u, v))] at hh
      exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left herr hCbg.le)
    have hscale : |ε * Bjet| ≤ Cbg * ε := by
      rw [abs_mul, abs_of_nonneg hε.1.le]
      simpa only [mul_comm ε Cbg] using
        mul_le_mul_of_nonneg_left (hfj i (by omega) _ hmemB) hε.1.le
    calc
      |(Ajet - Bshift) - (1 - ε) * (paired - Bjet)| =
          |(Ajet - (1 - ε) * paired) + (Bjet - Bshift) - ε * Bjet| := by congr 1; ring
      _ ≤ |Ajet - (1 - ε) * paired| + |Bjet - Bshift| + |ε * Bjet| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ C * ε := by
        have h := add_le_add (add_le_add hpaired hshift) hscale
        dsimp only [C]
        linarith only [h]
  have hcompare (hPull : ∀ v ∈ Ico (u / 2) 0, f (r (u, v)) = φ (u, v)) :
    estimate := by
    have hvalues (v : ℝ) (hv : v ∈ Icc vc b) : f (r (u, v)) = φ (u, v) :=
      hPull v ⟨(hcontain hv).1, hv.2.trans_lt hb⟩
    have hjetsB := cin_background_bondi_jets hn hu.2 hV₀ hab hb hcontain hsol
      (fun v hv => (hbg v (hcontain hv)).1) hf hEnd hmem hvalues
    intro ρ hρ i hi
    have hρ' : ρ ∈ (fun v => rε (u, v)) '' Icc vc b := by
      change ρ ∈ fixedUSlice (bondiMap rε '' S) u at hρ
      rwa [fixed_u_bondi_image, hs] at hρ
    obtain ⟨v, hv, rfl⟩ := hρ'
    have h := hdefect v (hp v hv) i hi
    dsimp only at h
    rw [hjetsB i hi v hv, sub_self, mul_zero, sub_zero] at h
    exact h
  refine ⟨hJE, hcompare, ?_, hdefect⟩
  by_cases hneg : ∃ W ∈ Ioo 0 V₀, rb (u, W) < 0
  · exact Or.inr hneg
  left
  apply hcompare
  intro v hv
  exact (cin_background_pullback_or_negative (by omega : 1 ≤ n) hu.2 hV₀ hd hsol hcenter
    hmargin hv (hbg v ⟨hv.1, hv.2.le⟩).1).resolve_right hneg

/-- The incoming radius inclusion holds for every background admitted by CIN.
The common-radius estimate follows from scalar pullback on the paired incoming interval.
Any failure of the estimate forces a negative radius on the open exterior cone. -/
theorem RIIE1_CIN_compare_on_cone
    (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ Cr > 0, ∀ Cφ > 0, ∀ C₀ > 0, ∀ CBD > 0,
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1 / 16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ Cbg > 0, ∀ d > 0,
    ∃ εin > 0, εin ≤ min E (eps1 uIn) ∧ ∃ C > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let P₀ := b0P n uIn V₀
      let DB := b0D uIn
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ P₀ Ωb rb φb →
      HasCenterData DB (phiCenterLog c) (paperLapse n Ωb) r φ →
      let J := Icc 0 (rb (uIn, V₀))
      let f := RiiEps.backgroundConeData n uIn V₀ rb φb
      ContDiffOn ℝ 3 f J →
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) →
      (∀ v ∈ Icc (uIn / 2) 0, d ≤ r (uIn, v) ∧ r (uIn, v) ≤ rb (uIn, V₀) - d) →
      (∀ v ∈ Icc (uIn / 2) 0,
        let p := (uIn, b0Vchart n v)
        0 < partialV P₀ rb p ∧ |partialV P₀ φb p| ≤ Cbg) →
      ∀ ε ∈ Ioo 0 εin,
        let S := RrChainC.firstStrip c Λ uIn ε
        let T := EpsChainB.firstStripV n c Λ uIn ε
        let vc := vCurveEps c Λ ε uIn
        let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
        ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
          (∀ p ∈ S, 0 < partialV D rε p) →
        let R := rε ∘ inv
        let Φ := φε ∘ inv
        let P := differenceV T n ε Φ (fun p => (1 - ε) * φb p)
        let Dr := BdBondi.radial DB r
        let Drε := BdBondi.radial D rε
        |φε (uIn, vc) - (1 - ε) * φ (uIn, vc)| ≤
          C₀ * ε * r (uIn, vc) * |uIn|^(1 + α / (2 * c^2) - α - 2 * θ) →
        (∀ V, (uIn, V) ∈ T →
          |R (uIn, V) - rb (uIn, V)| ≤ Cr * θ⁻¹ * ε * |uIn|^(c^2 + 2 - θ) ∧
          |P (uIn, V)| ≤ Cφ * θ⁻¹^2 * ε *
            (|uIn|^(c^2 + 1 - 2 * θ) +
              (1 + Real.log (1 / |V|)) * |V|^((n : ℝ) - 1) * |uIn|^(-(1 / 2 : ℝ)))) →
        (∀ v, (uIn, v) ∈ S → ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φε (uIn, v) - (1 - ε) * (Dr^[j]) φ (uIn, v)| ≤
            CBD * (ε * |uIn|^(-(j : ℝ) - η) +
              ε * |b0Vchart n v| * |uIn|^(-10 : ℝ))) →
        let chart := Gt36.bondiMap rε
        let Jε := BondiConv2.fixedUSlice (chart '' S) uIn
        let fε := fun ρ => φε (Function.invFunOn chart S (uIn, ρ))
        let estimate := ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C * ε
        Jε ⊆ J ∧
          ((∀ v ∈ Ico (uIn / 2) 0, f (r (uIn, v)) = φ (uIn, v)) → estimate) ∧
          (estimate ∨ ∃ W ∈ Ioo 0 V₀, rb (uIn, W) < 0) := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hηcap, h⟩ :=
    RIIE1_CIN_compare_background_jets h_IIF_PHI h_IIF_R h_O2_D2 h_RIIE1_BD n hn Λ hΛ
  refine ⟨η₀, hη₀, hηcap, ?_⟩
  intro η hη θ Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  obtain ⟨U, hU, hU₁, E, hE, hE₁₆, h⟩ := h η hη Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  refine ⟨U, hU, hU₁, E, hE, hE₁₆, ?_⟩
  intro u hu Cbg hCbg d hd
  obtain ⟨εin, hεin, hεcap, C, hC, h⟩ := h u hu Cbg hCbg d hd
  refine ⟨εin, hεin, hεcap, C, hC, ?_⟩
  intro V₀ hV₀ Ωb rb φb P₀ DB r φ hsol hcenter J f hf hfj hmargin hbg ε hε
    S T vc inv D Ωε rε φε hSD hεsol hpos Rε Φ P Dr Drε htrace hIIF hBD chart Jε fε estimate
  obtain ⟨hJE, hcompare, hcases, _⟩ := h V₀ hV₀ Ωb rb φb hsol hcenter hf hfj hmargin hbg ε hε
    D Ωε rε φε hSD hεsol hpos htrace hIIF hBD
  exact ⟨hJE, hcompare, hcases⟩

/-- Equal-radius convergence through order two for the fixed background interval. -/
theorem RIIE1_CIN_of_skel
    (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD) :
    Skel.RIIE1_CIN := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hηcap, h⟩ :=
    RIIE1_CIN_compare_on_cone h_IIF_PHI h_IIF_R h_O2_D2 h_RIIE1_BD n hn Λ hΛ
  refine ⟨η₀, hη₀, hηcap, ?_⟩
  intro η hη θ Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  obtain ⟨U, hU, hU₁, E, hE, hE₁₆, h⟩ := h η hη Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  refine ⟨U, hU, hU₁, E, hE, hE₁₆, ?_⟩
  intro u hu Cbg hCbg d hd
  obtain ⟨εin, hεin, hεcap, C, hC, h⟩ := h u hu Cbg hCbg d hd
  refine ⟨εin, hεin, hεcap, C, hC, ?_⟩
  intro V₀ hV₀ Ωb rb φb P₀ DB r φ hsol hcenter J f hf hfj hmargin hbg hPull ε hε
    S T vc inv D Ωε rε φε hSD hεsol hpos Rε Φ P Dr Drε htrace hIIF hBD chart Jε fε
  obtain ⟨hJE, hcompare, _⟩ := h V₀ hV₀ Ωb rb φb hsol hcenter hf hfj hmargin hbg ε hε
    D Ωε rε φε hSD hεsol hpos htrace hIIF hBD
  exact ⟨hJE, hcompare hPull⟩

set_option linter.unusedVariables false in
/-- The earlier pullback reduction retains its argument list for existing callers. -/
theorem RIIE1_CIN_reduce_background_pullback
    (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD)
    (hPull : ∀ (n : ℕ), 4 ≤ n → ∀ (Λ u V₀ : ℝ), Λ < 0 → u < 0 → 0 < V₀ →
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n u V₀) Ωb rb φb →
      HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ωb)
        (rb ∘ toUV n) (φb ∘ toUV n) →
      ContDiffOn ℝ 3 (backgroundConeData n u V₀ rb φb) (Icc 0 (rb (u, V₀))) →
      ∀ (d : ℝ), 0 < d →
      (∀ v ∈ Icc (u / 2) 0, d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) →
      (∀ v ∈ Icc (u / 2) 0, 0 < partialV (b0P n u V₀) rb (u, b0Vchart n v)) →
      ∀ v ∈ Ico (u / 2) 0,
        backgroundConeData n u V₀ rb φb (rb (u, b0Vchart n v)) = φb (u, b0Vchart n v)) :
    Skel.RIIE1_CIN :=
  RIIE1_CIN_of_skel h_IIF_PHI h_IIF_R h_O2_D2 h_RIIE1_BD

/-- The earlier trapped-zero alternative for the corrected CIN statement. -/
theorem RIIE1_CIN_of_skel_or_trapped_zero
    (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_D2 : Skel.O2_D2) (h_RIIE1_BD : Skel.RIIE1_BD) :
    Skel.RIIE1_CIN ∨
    ∃ (n : ℕ) (Λ u V₀ Cbg d : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      let P₀ := b0P n u V₀
      let J := Icc 0 (rb (u, V₀))
      let f := backgroundConeData n u V₀ rb φb
      4 ≤ n ∧ Λ < 0 ∧ u < 0 ∧ 0 < V₀ ∧ 0 < Cbg ∧ 0 < d ∧
      IsDoubleNullSolution 3 Λ P₀ Ωb rb φb ∧
      HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ωb)
        (rb ∘ toUV n) (φb ∘ toUV n) ∧
      ContDiffOn ℝ 3 f J ∧
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) ∧
      (∀ v ∈ Icc (u / 2) 0,
        d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) ∧
      (∀ v ∈ Icc (u / 2) 0,
        0 < partialV P₀ rb (u, b0Vchart n v) ∧ |partialV P₀ φb (u, b0Vchart n v)| ≤ Cbg) ∧
      (∃ v ∈ Ico (u / 2) 0, f (rb (u, b0Vchart n v)) ≠ φb (u, b0Vchart n v)) ∧
      ∃ Z ∈ Ioo 0 V₀, (∀ V ∈ Ico 0 Z, 0 < rb (u, V)) ∧ rb (u, Z) = 0 ∧
        partialU P₀ rb (u, Z) < 0 ∧ partialV P₀ rb (u, Z) < 0 ∧
        1 < hawkingMass Λ P₀ Ωb rb (u, Z) :=
  Or.inl (RIIE1_CIN_of_skel h_IIF_PHI h_IIF_R h_O2_D2 h_RIIE1_BD)

end CriticalCollapse.Cond
