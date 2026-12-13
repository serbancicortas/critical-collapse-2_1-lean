module

public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.Skel.O2_J2
public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.CondO2_MJ.Geometry
public import CriticalCollapse.Proofs.CondO2_MJ.Energy
public import CriticalCollapse.Proofs.CondO2_MJ.CurveIntegral
import CriticalCollapse.Proofs.O2Chain.ThirdSourceUniform
import CriticalCollapse.Proofs.EpsChainB.FirstStripWeights
import CriticalCollapse.Proofs.B0ChainB.PaperChart
import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom NCData O2Chain DoubleNull O2MJ

/-- RR-O2 §4 on the audited first-strip interface. The bootstrap-dependent
J1 and J3 coefficients are absorbed by shrinking the initial cone. The
matching-curve rows supply the inputs to the integrated J2 estimate,
whose coefficient is fixed before the bootstrap constants. -/
theorem O2_MJ_of_skel (h_O2_ID : Skel.O2_ID) (h_O2_J2 : Skel.O2_J2) : Skel.O2_MJ := by
  intro n hn Λ hΛ B hB c α κ K hK
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
    change b0c n ^ 2 = _
    rw [b0c_sq_eq n hn]
    have hn₀ : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hq := o2J2_positiveGap n hn c hc
  have hχ : 0 < c ^ 2 := by linarith [hq.1]
  have hα : 0 ≤ α := by change 0 ≤ c ^ 2 * (c ^ 2 + 1); positivity
  have hgap : 0 < 2 - α := hq.2.2
  have hκ : 0 < κ := half_pos hgap
  have hκ₁ : κ / 2 ≤ 1 := by change (2 - α) / 2 / 2 ≤ 1; linarith
  obtain ⟨ηi, hηi, _, hIDcut⟩ := h_O2_ID n hn Λ hΛ
  obtain ⟨ηj, hηj, hηjmax, hJ2cut⟩ := h_O2_J2 n hn Λ hΛ B K hB hK
  obtain ⟨Ug, hUg, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  have hη₀max := (min_le_right ηi ηj).trans hηjmax
  refine ⟨min ηi ηj, lt_min hηi hηj, hη₀max, ?_⟩
  intro η hη θ
  obtain ⟨Ui, hUi, Ei, hEi, _⟩ := hIDcut η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨Uj, hUj, Ej, hEj, Cj, hCj, hmargin, hJ2⟩ :=
    hJ2cut η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ B hB
  have hmargin' : 2 - α - K * θ ≥ κ + (2 - α) / 4 := by
    change 2 - α - K * θ ≥ (2 - α) / 2 + (2 - α) / 4
    linarith only [hmargin]
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθ₁ : θ ≤ 1 / 4 := by
    change η / (40 * (n : ℝ)) ≤ 1 / 4
    apply (div_le_iff₀ (by positivity : 0 < 40 * (n : ℝ))).mpr
    linarith only [hη.2.trans hη₀max, hα, hnR]
  let H := 1 + Real.log 2
  let Cq := |Λ| / 4 * Real.exp (B * H) * B ^ 2 / (κ / 2) / (3 * κ / 2)
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  let C := 2 + Cj + Cq
  refine ⟨C, by dsimp [C]; linarith, hmargin', ?_⟩
  intro M1 M2 M3 M4 hM1 hM2 hM3 hM4
  let A := M3 + M4
  have hA : 0 ≤ A := add_nonneg hM3 hM4
  obtain ⟨U1, hU1, C1, hC1, hfirst⟩ :=
    o2Mj_firstSourceEnergy n hn c Λ A B θ hΛ hc hA hB.le hθ hθ₁
  let Ubase := min U1 (min Ug (min (1 / 2) (min Ui Uj)))
  have hUbase : 0 < Ubase := lt_min hU1 (lt_min hUg (lt_min (by norm_num) (lt_min hUi hUj)))
  obtain ⟨U3, hU3, hU3base, hthird⟩ :=
    o2Mj_thirdSource_uniform n hn c Λ A hΛ hc hA M1 M2 B Ubase hM1 hM2 hB.le hUbase
  have hspare : 0 < 1 + c ^ 2 - θ - κ := by
    change 0 < 1 + c ^ 2 - θ - (2 - α) / 2
    linarith [hq.1]
  obtain ⟨U, hU, hU3', hsmall⟩ := o2Boot_chooseSmallness (ι := Unit)
    (fun _ => C1) (fun _ => 1 + c ^ 2 - θ - κ) (fun _ => hspare) U3 hU3
  have hUb := hU3'.trans hU3base
  have hUU1 := hUb.trans (min_le_left U1 _)
  have hUUg := hUb.trans ((min_le_right U1 _).trans (min_le_left Ug _))
  have hUhalf : U ≤ 1 / 2 := hUb.trans
    ((min_le_right U1 _).trans ((min_le_right Ug _).trans (min_le_left _ _)))
  let E := min (1 / 16) (min Ei Ej)
  refine ⟨U, hU, E, lt_min (by norm_num) (lt_min hEi hEj), ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hbg hcenter ε hε d S D Ω r φ
    De Ωe re φe hSDe hEsol T hT hcurve γ γe dv dve ell X Y vc uc J Je g ge q qe Q Qe F Fe
    hpoint hdata Bbg δℓ hboundary Φ hboot p hp
  have hε16 : ε ≤ 1 / 16 := (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hεhalf : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, hε16.trans (by norm_num)⟩
  have huIn_g : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUUg).trans huIn.1, huIn.2⟩
  have hIn : uIn < uEps ε := ((bn01_between_iff huIn.2
    (by linarith only [hUhalf, huIn.1]) hε.1).mpr (hε.2.trans_le (min_le_right _ _))).1
  have hd_eq : d = (1 - ε) * c := rfl
  have hd₂ : d ^ 2 = (1 - ε) ^ 2 * c ^ 2 := by rw [hd_eq, mul_pow]
  have hd₀ : 0 < d ^ 2 := by
    rw [hd₂]
    exact mul_pos (sq_pos_of_pos (by linarith)) hχ
  have hd_le : d ^ 2 ≤ c ^ 2 := by
    rw [hd₂]
    simpa using mul_le_mul_of_nonneg_right (by nlinarith [hε.1, hε16] : (1 - ε) ^ 2 ≤ 1) hχ.le
  have hd_lo : 3 / 4 ≤ d ^ 2 := by
    rw [hd₂]
    calc
      3 / 4 ≤ (15 / 16 : ℝ) ^ 2 * (7 / 8) := by norm_num
      _ ≤ _ := mul_le_mul (by nlinarith only [hε16, sq_nonneg (ε - 1 / 16)])
        hq.1 (by norm_num) (sq_nonneg _)
  have hd_α : 2 - alphaEps c ε ≤ 1 := by
    change 2 - d ^ 2 * (d ^ 2 + 1) ≤ 1
    have := mul_le_mul hd_lo (show (7 / 4 : ℝ) ≤ d ^ 2 + 1 by linarith)
      (by norm_num) hd₀.le
    linarith
  have hdiffer := strip_differentiable hΛ hε.1 hIn hd₀ (hd_le.trans_lt hq.2.1) hd_α
  have hcoords (w : ℝ × ℝ) (hw : w ∈ S) :
      w.1 ∈ Icc uIn (uEps ε) ∧ w.2 < 0 ∧ |w.2| ≤ |w.1| ∧ |w.1| ≤ 1 := by
    obtain ⟨hu, hl, hr⟩ := (strip_mem hε.1 hΛ hd₀ w).mp hw
    exact hgeometry uIn huIn_g ε hεhalf w ⟨hu.1,hu.2.trans_lt (uEps_neg hε.1),hl,hr⟩
  have hSD : S ⊆ D := by
    intro w hw
    obtain ⟨hu,hv,hvu,_⟩ := hcoords w hw
    have hu₀ := hu.2.trans_lt (uEps_neg hε.1)
    exact ⟨hu.1, by rwa [abs_of_neg hv, abs_of_neg hu₀, neg_le_neg_iff] at hvu, hv⟩
  have hDsol : IsDoubleNullSolution 2 Λ D Ω r φ := GtMisc.gt19_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hbg).1
  have hSsol := Model2.isDoubleNullSolution_mono hDsol hSD hdiffer
  have hSesol := Model2.isDoubleNullSolution_mono hEsol hSDe hdiffer
  have hDr w hw := Model2.partialV_subset hSD hdiffer (p := w) hw
    (hDsol.2.2.2.1.differentiableOn (by norm_num) w (hSD hw))
  have hDer w hw := Model2.partialV_subset hSDe hdiffer (p := w) hw
    (hEsol.2.2.2.1.differentiableOn (by norm_num) w (hSDe hw))
  have hDu w hw := Model2.partialU_subset hSD hdiffer (p := w) hw
    (hDsol.2.2.2.2.1.differentiableOn (by norm_num) w (hSD hw))
  have hDeu w hw := Model2.partialU_subset hSDe hdiffer (p := w) hw
    (hEsol.2.2.2.2.1.differentiableOn (by norm_num) w (hSDe hw))
  have hDv w hw := Model2.partialV_subset hSD hdiffer (p := w) hw
    (hDsol.2.2.2.2.1.differentiableOn (by norm_num) w (hSD hw))
  have hDev w hw := Model2.partialV_subset hSDe hdiffer (p := w) hw
    (hEsol.2.2.2.2.1.differentiableOn (by norm_num) w (hSDe hw))
  have hγpos w (hw : w ∈ T) : 0 < γ w :=
    div_pos (hDsol.2.2.2.2.2.1 w (hSD (hT.1 hw))) (hpoint w hw).1
  have hγepos w (hw : w ∈ T) : 0 < γe w :=
    div_pos (hEsol.2.2.2.2.2.1 w (hSDe (hT.1 hw))) (hpoint w hw).2.1
  have hell (w : ℝ × ℝ) (hw : w ∈ S) : 0 ≤ ell w.1 := by
    have hz : 0 < |w.1| := abs_pos.mpr ((hcoords w hw).1.2.trans_lt (uEps_neg hε.1)).ne
    have hinv : 1 ≤ 1 / |w.1| := (le_div_iff₀ hz).mpr (by simpa using (hcoords w hw).2.2.2)
    change 0 ≤ 1 + Real.log (1 / |w.1|)
    linarith [Real.log_nonneg hinv]
  have hlog (w : ℝ × ℝ) (hw : w ∈ T) :
      |Real.log (γe w) - Real.log (γ w)| ≤ A * ε * ell w.1 ∧
      |Real.log (dve w) - Real.log (dv w)| ≤ A * ε * ell w.1 := by
    have H₁ := (hboot w hw).2.2.1
    rw [Real.log_div (hγepos w hw).ne' (hγpos w hw).ne'] at H₁
    have hscale := mul_nonneg hε.1.le (hell w (hT.1 hw))
    constructor
    · exact H₁.trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hM4) hscale)
    · exact (hboot w hw).2.2.2.trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hM3) hscale)
  have hs := (strip_mem hε.1 hΛ hd₀ p).mp (hT.1 hp)
  have hcp := hcoords p (hT.1 hp)
  have ha := hcp.1.2.trans_lt (uEps_neg hε.1)
  have hv := hcp.2.1
  let a := p.1
  let v := p.2
  let b := uc v
  have hb : b < 0 := o2Mj_characteristicEndpoint hd₀ hΛ hv
  have hab : a ≤ b := (o2Mj_curveOrder hd₀ hΛ ha hv).mp hs.2.1
  have hR := region_in_past hε.1 hΛ hd₀ hT hp
  have hslice (s : ℝ) (hs' : s ∈ Icc a b) : vc s ≤ v :=
    (o2Mj_curveOrder hd₀ hΛ (hs'.2.trans_lt hb) hv).mpr hs'.2
  have hcurveT (s : ℝ) (hs' : s ∈ Icc a b) : (s, vc s) ∈ T :=
    hR ⟨hs'.1,hs'.2,le_rfl,hslice s hs'⟩
  have huj : uIn ∈ Ico (-Uj) 0 :=
    ⟨(neg_le_neg (hUb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))).trans huIn.1, huIn.2⟩
  have hεj : ε ∈ Ioo 0 (min Ej (eps1 uIn)) :=
    ⟨hε.1, lt_min (hε.2.trans_le ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) (hε.2.trans_le (min_le_right _ _))⟩
  have hj := hJ2 uIn huj V0 hV0 Ωb rb φb hbg hcenter ε hεj De Ωe re φe hSDe hEsol
    T hT hcurve (fun u hu => (hpoint _ (hcurve u hu)).2.1)
    (fun u hu => ⟨(hboundary u hu).1, (hboundary u hu).2.1, (hdata u hu).2.2.1,
      (hboundary u hu).2.2.1, (hdata u hu).2.1⟩) (fun u hu => (hboundary u hu).2.2.2)
  have hJ2Integral := hj.2 a b hs.1.1 hab (hcoords _ (hT.1 (hcurveT b ⟨hab, le_rfl⟩))).1.2
  have haU : |a| ≤ U := by
    rw [abs_of_neg ha]
    have hlo : uIn ≤ a := hs.1.1
    linarith only [huIn.1, hlo]
  have haU₁ : a ∈ Ico (-U1) 0 := ⟨(neg_le_neg hUU1).trans (huIn.1.trans hs.1.1), ha⟩
  have haU₃ : a ∈ Ico (-U3) 0 := ⟨(neg_le_neg hU3').trans (huIn.1.trans hs.1.1), ha⟩
  have hraw (w : ℝ × ℝ) (hw : w ∈ T) :
      partialV D r w ≤ B * (1 + X w.1 * |w.2| ^ (-(c ^ 2))) := by
    have hy : 0 < Y w.2 := Real.rpow_pos_of_pos (abs_pos.mpr (hcoords w (hT.1 hw)).2.1.ne) _
    have hr := (hpoint w hw).1
    have hm : partialV D r w * Y w.2 ≤ dv w := by
      change _ ≤ 2 * (n : ℝ) * Y w.2 * partialV D r w
      calc
        _ = 1 * Y w.2 * partialV D r w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * (n : ℝ)) hy.le) hr.le
    have hscaled : partialV D r w * Y w.2 ≤
        (B * (1 + X w.1 * |w.2| ^ (-(c ^ 2)))) * Y w.2 := calc
      _ ≤ dv w := hm
      _ ≤ B * (X w.1 + Y w.2) := (hpoint w hw).2.2.1
      _ = _ := by
        rw [show |w.2| ^ (-(c ^ 2)) = (Y w.2)⁻¹ from Real.rpow_neg (abs_nonneg _) _]
        calc
          _ = B * (Y w.2 + X w.1 * ((Y w.2)⁻¹ * Y w.2)) := by
            rw [inv_mul_cancel₀ hy.ne', mul_one, add_comm]
          _ = _ := by ring
    exact le_of_mul_le_mul_right hscaled hy
  have h1 := hfirst ε hεhalf a haU₁ v hs.1.2 hv hs.2.1 hs.2.2
    D De Ω r φ Ωe re φe hDsol hEsol (hR.trans (hT.1.trans hSD)) (hR.trans (hT.1.trans hSDe))
    (fun w hw => ⟨(hpoint w (hR hw)).1, (hpoint w (hR hw)).2.1,
      hraw w (hR hw), (hpoint w (hR hw)).2.2.2.1, (hlog w (hR hw)).1, (hlog w (hR hw)).2⟩)
    (fun s hs' => let h := hdata s (hcoords _ (hT.1 (hcurveT s hs'))).1; ⟨h.1,h.2.1⟩)
  have h1' : (∫ s in a..b, |printedJ1 De Ωe re d Λ (s, v) - printedJ1 D Ω r d Λ (s, v)|)
      ≤ ε * |a| ^ κ := by
    have hx : 0 < |a| := abs_pos.mpr ha.ne
    have hpow : |a| ^ (1 + c ^ 2 - θ) = |a| ^ κ * |a| ^ (1 + c ^ 2 - θ - κ) := by
      rw [← Real.rpow_add hx, show κ + (1 + c ^ 2 - θ - κ) = 1 + c ^ 2 - θ by ring]
    calc
      _ ≤ C1 * ε * |a| ^ (1 + c ^ 2 - θ) := h1
      _ = (ε * |a| ^ κ) * (C1 * |a| ^ (1 + c ^ 2 - θ - κ)) := by rw [hpow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsmall () |a| ⟨hx, haU⟩)
        (mul_nonneg hε.1.le (Real.rpow_nonneg (abs_nonneg a) κ))).trans_eq (mul_one _)
  have h2 := hJ2Integral.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne) hcp.2.2.2 (by linarith : κ ≤ 2 - α - K * θ))
    (mul_nonneg hCj.le hε.1.le))
  let δu := fun w => partialU S φe w - (1 - ε) * partialU S φ w
  let δV := fun w => chartVPartial (RrChainC.firstStripIndex c ε) (d ^ 2) S φe w -
    (1 - ε) * chartVPartial n (c ^ 2) S φ w
  have hnegS : ∀ w ∈ S, w.2 < 0 := fun w hw => (hcoords w hw).2.1
  have hjet w (hw : w ∈ S) :
      differenceU (EpsChainB.firstStripV n c Λ uIn ε) Φ (fun z => (1 - ε) * φb z)
        (toUV n w) = δu w ∧
      differenceV (EpsChainB.firstStripV n c Λ uIn ε) n ε Φ (fun z => (1 - ε) * φb z)
        (toUV n w) = δV w := by
    simpa only [δu, δV, chartVPartial, hDu w hw, hDeu w hw, hDv w hw, hDev w hw] using
      chartDifference hn hc rfl hdiffer hnegS hSD hSDe
        (hDsol.2.2.2.2.1.differentiableOn (by norm_num))
        (hEsol.2.2.2.2.1.differentiableOn (by norm_num)) w hw
  have hδcont : ContinuousOn δV S := by
    have Hc (N x : ℝ) : ContinuousOn (fun w : ℝ × ℝ => 2 * N * |w.2| ^ x) S :=
      (continuous_snd.abs.continuousOn.rpow_const
        (fun w hw => Or.inl (abs_ne_zero.mpr (hnegS w hw).ne))).const_mul _
    exact ((Hc _ _).mul (contDiffOn_partialV (n := 1) hSesol.2.2.2.2.1 hdiffer).continuousOn).sub
      (((Hc _ _).mul (contDiffOn_partialV (n := 1) hSsol.2.2.2.2.1 hdiffer).continuousOn).const_mul _)
  have h1energy := (energy_eq hn hΛ hd₀ ha hv hs.2.1 (hR.trans hT.1)
    (hδcont.mono (hR.trans hT.1)) hjet).1 ▸ (hboot p hp).1
  have h2energy (t : ℝ) (ht : t ∈ Icc (vc a) v) :
      (∫ s in Icc a (uc t), |s| ^ (c ^ 2) * δu (s, t) ^ 2) ≤
        M2 * ε ^ 2 * |a| ^ ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) - 2 * η) := by
    have ht₀ := ht.2.trans_lt hv
    have htT : (a,t) ∈ T := hR ⟨le_rfl, hab, ht.1, ht.2⟩
    have hRt := (region_in_past hε.1 hΛ hd₀ hT htT).trans hT.1
    rw [← (energy_eq hn hΛ hd₀ ha ht₀ ht.1 hRt (hδcont.mono hRt) hjet).2]
    exact (hboot (a,t) htT).2.1
  have h3source := hthird ε hεhalf a haU₃ v η hs.1.2 hv hs.2.1 hs.2.2
    (hη.2.trans hη₀max) S Ω r φ Ωe re φe hSsol hSesol (hR.trans hT.1) (by
      intro w hw
      have hwt := hR hw
      have hws := hT.1 hwt
      obtain ⟨hr,hre,_,_,hΩ,hpu,hpv⟩ := hpoint w hwt
      have hVchart : |b0Vchart n w.2| = |w.2| ^ (1 / (2 * (n : ℝ))) := by
        rw [b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      simpa only [γ, γe, dv, dve, ell, hd_eq, RrChainC.firstStripIndex, NCData.cEps,
        Model2.renormLapse, chartVPartial, hDr w hws, hDer w hws,
        hDu w hws, hDv w hws, ← hVchart] using
        And.intro hr (And.intro hre (And.intro hΩ (And.intro hpu (And.intro hpv (hlog w hwt))))))
    h1energy h2energy
  have h3 :
      (∫ s in Icc a b, ∫ t in Icc (vc s) v,
        |printedSourceDensity De Ωe φe Λ (s,t) - printedSourceDensity D Ω φ Λ (s,t)|) ≤
        ε * |a| ^ κ := by
    refine le_trans ?_ h3source
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs'
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hst : (s,t) ∈ S := hT.1 (hR ⟨hs'.1,hs'.2,ht.1,ht.2⟩)
    simp only [printedSourceDensity, hDu _ hst, hDv _ hst, hDeu _ hst, hDev _ hst]
  have hJ : |Je p - J p| ≤ (2 + Cj) * ε * |a| ^ κ := by
    have htriangle := o2Mj_printedJ_triangle (c := c) hDsol hEsol hd₀ hΛ ha hv hs.2.1
      (hR.trans (hT.1.trans hSD)) (hR.trans (hT.1.trans hSDe))
      (fun w hw => (hpoint w (hR hw)).1.ne') (fun w hw => (hpoint w (hR hw)).2.1.ne')
    exact (htriangle.trans (add_le_add (add_le_add h1' h2) h3)).trans_eq (by ring)
  have hccont : Continuous (vCurve d Λ) := by
    rw [funext (Riid288.vCurve_eq (Λ := Λ) hd₀)]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  have hgc {D' : Set (ℝ × ℝ)} {O R P : ℝ × ℝ → ℝ}
      (hsol : IsDoubleNullSolution 2 Λ D' O R P) (hsub : T ⊆ D')
      (hpos : ∀ w ∈ T, 0 < partialV D' R w) :
      ContinuousOn (fun t => Model2.renormLapse D' O R (t, vc t)) (Icc a b) := by
    have hΓ : ContinuousOn (Model2.renormLapse D' O R) T :=
      (hsol.2.2.1.continuousOn.mono hsub).div
        ((contDiffOn_partialV (n := 1) (hsol.2.2.2.1.of_le (by norm_num))
          hsol.2.1).continuousOn.mono hsub) (fun w hw => (hpos w hw).ne')
    exact hΓ.comp (continuousOn_id.prodMk hccont.continuousOn) hcurveT
  have hQ : |Qe p - Q p| ≤ Cq * ε * |a| ^ κ :=
    curveIntegralBound (Λ := Λ) (α := α) (σ := c ^ 2 * (d ^ 2 + 1)) (g := g) (ge := ge)
      hab hb hcp.2.2.2 rfl hκ hκ₁
      (by change c ^ 2 * (d ^ 2 + 1) ≤ c ^ 2 * (c ^ 2 + 1); gcongr)
      hB.le hH hε.1.le
      (hgc hDsol (hT.1.trans hSD) (fun w hw => (hpoint w hw).1))
      (hgc hEsol (hT.1.trans hSDe) (fun w hw => (hpoint w hw).2.1)) (by
        intro t ht
        have htT := hcurveT t ht
        have htS := hT.1 htT
        have htV : toUV n (t,vc t) ∈ EpsChainB.firstStripV n c Λ uIn ε :=
          mem_image_of_mem _ htS
        have htdata := hdata t (hcoords _ htS).1
        exact ⟨hγpos _ htT,hγepos _ htT,htdata.2.2.1,htdata.2.2.2,
          EpsChainB.firstStripV_epsilonLogCap hε.1 (hεhalf.2.trans (by norm_num)) htV⟩)
  constructor
  · exact hJ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCq) hε.1.le)
      (Real.rpow_nonneg (abs_nonneg a) κ))
  · change |Real.log (Real.exp (Je p - Qe p) / Real.exp (J p - Q p))| ≤ _
    rw [← Real.exp_sub, Real.log_exp,
      show Je p - Qe p - (J p - Q p) = (Je p - J p) + -(Qe p - Q p) by ring]
    calc
      _ ≤ |Je p - J p| + |Qe p - Q p| := by
        simpa only [abs_neg] using abs_add_le (Je p - J p) (-(Qe p - Q p))
      _ ≤ (2 + Cj) * ε * |a| ^ κ + Cq * ε * |a| ^ κ := add_le_add hJ hQ
      _ = _ := by dsimp [C]; ring

end CriticalCollapse.Cond
