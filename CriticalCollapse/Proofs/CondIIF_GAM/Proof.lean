module

public import CriticalCollapse.Proofs.Skel.IIF_GAM
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.B0ChainB.PaperChart
import CriticalCollapse.Proofs.MiscBGB.FirstStripGammaEstimate
import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
import CriticalCollapse.Proofs.MiscBGB.FirstStripMultiplier
import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry
import CriticalCollapse.Proofs.MiscBGB.GammaSourceMargins
import CriticalCollapse.Proofs.O2Chain.StripGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain MiscBGB

private theorem lapse_differentiable {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hp : p ∈ D)
    (hr : partialV D r p ≠ 0) :
    DifferentiableWithinAt ℝ (Model2.renormLapse D Ω r) D p := by
  have hΩ : ContDiffOn ℝ 1 Ω D := hs.2.2.1.of_le (by norm_num)
  have hR : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩd : DifferentiableWithinAt ℝ Ω D p := hΩ.differentiableOn one_ne_zero p hp
  have hInv : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p :=
    (DoubleNull.differentiableWithinAt_partialV hR hs.2.1 hp).inv hr
  have hMul : DifferentiableWithinAt ℝ (fun q => Ω q * (partialV D r q)⁻¹) D p := by
    fun_prop
  change DifferentiableWithinAt ℝ (fun q => Ω q / partialV D r q) D p
  simpa only [div_eq_mul_inv] using hMul

private theorem lapse_chart_equation {Λ m q : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hp : p ∈ D) (hr : partialV D r p ≠ 0) :
    chartVPartial m q D (Model2.renormLapse D Ω r) p =
      Model2.renormLapse D Ω r p * r p / chartVPartial m q D r p *
        (chartVPartial m q D φ p) ^ 2 := by
  unfold chartVPartial
  have he := gamma_outgoing_equation hs hp hr
  change partialV D (Model2.renormLapse D Ω r) p =
    Model2.renormLapse D Ω r p * r p / partialV D r p * (partialV D φ p)^2 at he
  rw [he]
  field_simp

/-- Corollary IIH, equation (5.1) and the printed II-h estimate.
The audited target supplies the pointwise predecessor rows and the
three interfaces give a common admissible loss threshold. -/
theorem IIF_GAM_of_skel (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R)
    (h_O2_BOOT : Skel.O2_BOOT) : Skel.IIF_GAM := by
  intro n hn c α
  -- The pointwise rows are given for the actual Λ. Choose the threshold
  -- using one fixed negative value so that it depends only on n.
  have hΛref : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨ηP, hηP, hηPcap, _⟩ := h_IIF_PHI n hn (-1) hΛref
  obtain ⟨ηR, hηR, _, _⟩ := h_IIF_R n hn (-1) hΛref
  obtain ⟨ηO, hηO, _, _⟩ := h_O2_BOOT n hn (-1) hΛref
  let η₀ := min ηP (min ηR ηO)
  refine ⟨η₀, lt_min hηP (lt_min hηR hηO), (min_le_left _ _).trans hηPcap, ?_⟩
  intro Λ hΛ η hη θ B hB
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 7 / 8 ≤ c ^ 2 := hc.symm ▸ (strip_exponent_margins hn).1
  have hη1 : η ≤ 1 := by
    have hcap := hη.2.trans ((min_le_left ηP (min ηR ηO)).trans hηPcap)
    change η ≤ (2 - c^2 * (c^2 + 1)) / 40 at hcap
    nlinarith only [hcap, mul_nonneg (sq_nonneg c) (show 0 ≤ c^2 + 1 by positivity)]
  obtain ⟨hθ, hθ1, hθη, hwidthExp⟩ := iifGam_source_loss_margins hn hη.1 hη1
  let β := (c^2 + 2) / (2 * (n : ℝ))
  have hwidthExp' : 4 * θ ≤ β * (η / 2) := by simpa only [β, θ, hc] using hwidthExp
  obtain ⟨Z, hZ, hwidth⟩ := firstStrip_uniform_source_width hn hc hΛ
  obtain ⟨UG, hUG, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨UB, hUB, hUB1, _, EB, hEB, hEB16, _, _, _⟩ := iifBg hn hΛ
  let Br := B * θ⁻¹
  let Bp := B * θ⁻¹^2
  let A := B^3 + B
  let L := 1 + Real.log 2
  let K := Real.exp (2 * B * L) * (2 * B + 3 * Br)
  have hBr : 0 < Br := mul_pos hB (inv_pos.mpr hθ)
  have hBp : 0 ≤ Bp := mul_nonneg hB.le (sq_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : B ≤ A := le_add_of_nonneg_left (by positivity)
  have hA₃ : B^3 ≤ A := le_add_of_nonneg_right hB.le
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (by positivity)
  obtain ⟨C, hC, hbound⟩ := iifGam_quantitative_bracket hA hBp hK hL hθ hθ1
    hη.1 (hη1.trans (by norm_num)) hZ.le hθη hwidthExp'
  let U := min UG (UB / 2)
  let E := min (1 / (200 * (n : ℝ)^2)) (min EB (6 * Br)⁻¹)
  refine ⟨C, hC, U, lt_min hUG (by positivity), E,
    lt_min (by positivity) (lt_min hEB (by positivity)), min_le_left _ _, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hSol _ ε hε cε S T DB Ω r φ D Ωε rε φε hSD hSolε
    γ γε V dv dvε ℓ X Y inv Φ scaled P δm hRows hDiff z hz p x W a κ Δγ
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have hu1 : -1 < uIn := by
    have hU : U ≤ UB / 2 := min_le_right _ _
    linarith only [huIn.1, hU, hUB1]
  have heE := hε.2.trans_le (min_le_left _ _)
  have he16 : ε ≤ 1/16 :=
    heE.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hEB16))
  have he1 : ε ≤ 1 := he16.trans (by norm_num)
  have huε := ((bn01_between_iff huIn.2 hu1 hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have hce : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hvEnd := vCurveEps_neg c Λ ε _ hΛ hce (uEps_neg hε.1)
  have hmem {w : ℝ × ℝ} (hw : w ∈ T) :
      inv w ∈ S ∧ w.2 < 0 ∧ toUV n (inv w) = w := by
    obtain ⟨q, hq, rfl⟩ := hw
    have hqv := hq.2.trans_lt hvEnd
    have heq : inv (toUV n q) = q := Prod.ext rfl (b0vOfV_b0Vchart hn hqv)
    exact ⟨heq.symm ▸ (show q ∈ S from hq), b0Vchart_neg hqv, congrArg (toUV n) heq⟩
  have hT : T = firstStripCommonDomain n c Λ ε uIn := by
    apply congrArg (fun s : Set (ℝ × ℝ) => toUV n '' s)
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq.1.1, hq.1.2.1⟩, hq.1.2.2.1, hq.2⟩
    · intro hq
      exact ⟨⟨hq.1.1, hq.1.2, hq.2.1, (hq.2.2.trans_lt hvEnd).le⟩, hq.2.2⟩
  have hUnique : UniqueDiffOn ℝ T := hT.symm ▸
    (firstStripCommonDomain_geometry hn hc hΛ hε.1 he16 huε).1
  have hphysical {q : ℝ × ℝ} (hq : q ∈ S) :=
    hgeom uIn huG ε ⟨hε.1, he16.trans (by norm_num)⟩ q (by
      refine ⟨hq.1.1, hq.1.2.1.trans_lt (uEps_neg hε.1), ?_, ?_⟩
      · change vCurve (cEps c ε) Λ q.1 ≤ q.2
        rw [← Eps290.vCurveEps_eq_vCurve]
        exact hq.1.2.2.1
      · change q.2 ≤ vCurve (cEps c ε) Λ (uEps ε)
        rw [← Eps290.vCurveEps_eq_vCurve]
        exact hq.2)
  have hSB : S ⊆ DB := by
    intro q hq
    obtain ⟨huq, hvq, hqu, _⟩ := hphysical hq
    rw [abs_of_neg hvq, abs_of_neg (huq.2.trans_lt (uEps_neg hε.1))] at hqu
    exact ⟨huq.1, neg_le_neg_iff.mp hqu, hvq⟩
  obtain ⟨hp, hzv, hto⟩ := hmem hz
  obtain ⟨hpu, hpv, hpvu, hx1⟩ := hphysical hp
  have hpB : p ∈ DB := hSB hp
  have hpD : p ∈ D := hSD hp
  have hx : 0 < x := abs_pos.mpr (hpu.2.trans_lt (uEps_neg hε.1)).ne
  have hz0 : 0 < |z.2| := abs_pos.mpr hzv.ne
  have hVeq : b0Vchart n p.2 = z.2 := congrArg Prod.snd hto
  have hrb : r p = rb z := congrArg rb hto
  have hz1 : |z.2| ≤ 1 := by
    have hpv1 := hpvu.trans hx1
    rw [← hVeq, b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) hpv1 (by positivity)
  have hwidthz : |z.2| ≤ Z * x^β :=
    hVeq ▸ hwidth ε p.1 p.2 hε.1 he16 hpu.2 hpv hp.1.2.2.1
  have hscale : ε * ℓ x ≤ L := firstStrip_epsilon_log_scale hε.1 he1 hpu.2
  have hPaper3 := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hSol).1
  have hPaper : IsDoubleNullSolution 2 Λ DB Ω r φ :=
    ⟨by norm_num, hPaper3.2.1, hPaper3.2.2.1.of_le (by norm_num),
      hPaper3.2.2.2.1.of_le (by norm_num), hPaper3.2.2.2.2.1.of_le (by norm_num),
      hPaper3.2.2.2.2.2⟩
  obtain ⟨hrv, hrεv, hLower, hLapse, hrLower, hrUpper, hScalar, hLog, hLogR⟩ := hRows p hp
  obtain ⟨hRadius, hP⟩ := hDiff z hz
  let J := 2 * (n : ℝ) * |z.2|^(2 * (n : ℝ) - 1)
  let Jε := vEpsFactor n ε z.2 * J
  have hJ : J = 2 * (n : ℝ) * |p.2|^(c^2) := by
    dsimp only [J]
    rw [← hVeq, background_chart_power_weight hn]
  have hIndex : nEps n ε = RrChainC.firstStripIndex c ε := by
    unfold nEps RrChainC.firstStripIndex cEps
    rw [mul_pow, hc]
  have hJε : Jε = 2 * RrChainC.firstStripIndex c ε * |p.2|^(cε^2) := by
    dsimp only [Jε, J]
    rw [← hVeq, firstStrip_own_chart_jacobian hn hpv, hIndex]
  have hJ0 : 0 < J := by dsimp [J]; positivity
  have hJε0 : 0 < Jε :=
    mul_pos (iifR_vEpsFactor_log (by omega : 1 ≤ n) hε.1.le he1 hzv hz1).1 hJ0
  have hrv' : 0 < partialV DB r p := (mul_pos_iff_of_pos_left hJ0).mp (by
    rw [hJ]
    exact hrv)
  have hrεv' : 0 < partialV D rε p := (mul_pos_iff_of_pos_left hJε0).mp (by
    rw [hJε]
    exact hrεv)
  have hg : 0 < γ p := div_pos (hPaper.2.2.2.2.2.1 p hpB) hrv'
  have hge : 0 < γε p := div_pos (hSolε.2.2.2.2.2.1 p hpD) hrεv'
  have hr : 0 < r p := (by positivity : 0 < x / 3).trans_le hrLower
  have hchain {F : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hm : S ⊆ F) (hf : DifferentiableWithinAt ℝ f F p) :
      partialV T (f ∘ inv) z = J * partialV F f p := by
    have hder := (background_power_chart 2 hn).symm.hasDerivWithinAt (by norm_num) hzv
    rw [background_inverse_power_jacobian n hzv] at hder
    exact (DoubleNull.partial_comp_reparam (hUnique z hz)
      (fun _ _ => mem_univ _) (fun _ hw => (hmem hw).2.1)
      (fun _ hw => hm (hmem hw).1) (hasDerivWithinAt_id z.1 univ) hder hf).2
  have hdγ := hchain hSB (lapse_differentiable hPaper hpB hrv'.ne')
  have hdγε := hchain hSD (lapse_differentiable hSolε hpD hrεv'.ne')
  have hΔ : Δγ = dvε γε p - dv γ p := by
    change vEpsFactor n ε z.2 * partialV T (γε ∘ inv) z - partialV T (γ ∘ inv) z = _
    rw [hdγε, hdγ, ← mul_assoc]
    change Jε * partialV D γε p - J * partialV DB γ p = _
    rw [hJε, hJ]
    rfl
  have hφε : ContDiffOn ℝ 1 φε D := hSolε.2.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 1 φ DB := hPaper.2.2.2.2.1.of_le (by norm_num)
  have hφScaled : ContDiffOn ℝ 1 (fun q => (1 - ε) * φ q) DB :=
    contDiffOn_const.mul hφ
  have hScaled : EqOn scaled ((fun q => (1 - ε) * φ q) ∘ inv) T := by
    intro w hw
    change (1 - ε) * φb w = (1 - ε) * φb (toUV n (inv w))
    rw [(hmem hw).2.2]
  have hPId : P z = dvε φε p - (1 - ε) * dv φ p := by
    change vEpsFactor n ε z.2 * partialV T (φε ∘ inv) z - partialV T scaled z = _
    rw [Calc.partialV_congr hScaled hz, hchain hSB (hφScaled.differentiableOn one_ne_zero p hpB),
      hchain hSD (hφε.differentiableOn one_ne_zero p hpD),
      GT03.partialV_const_mul (1 - ε) (hPaper.2.1 p hpB)
        (hφ.differentiableOn one_ne_zero p hpB), ← mul_assoc]
    change Jε * partialV D φε p - J * ((1 - ε) * partialV DB φ p) = _
    rw [hJε, hJ]
    dsimp only [dv, dvε, chartVPartial]
    ring
  have hId : Δγ = W * (((1 + κ) * (1 - ε)^2 - 1) * (dv φ p)^2 +
      (1 + κ) * (2 * (1 - ε) * P z * dv φ p + (P z)^2)) := by
    have hEqε : dvε γε p = γε p * rε p / dvε rε p * (dvε φε p)^2 :=
      lapse_chart_equation hSolε hpD hrεv'.ne'
    have hEq : dv γ p = γ p * r p / dv r p * (dv φ p)^2 :=
      lapse_chart_equation hPaper hpB hrv'.ne'
    rw [hΔ, hEqε, hEq, hPId]
    simpa only [W, κ, a, δm, ← hrb] using
      (iifGam_factorization (ε := ε) (φv := dv φ p) (φve := dvε φε p)
        (g := γ p) (ge := γε p) (re := rε p) hg.ne' hr.ne' hrv hrεv)
  have hRel := (iifGam_radius_relative hx hx1 hθ hθ1 ha hBr hε.1.le
    (heE.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hrLower
    (show |rε p - r p| ≤ Br * ε * x^(c^2+2-θ) by simpa only [hrb] using hRadius)).2
  have hk := iifGam_kappa_from_logs hg hge hr hrv hrεv hB.le hscale hLog hLogR hRel
  have hXY : 0 < X x + Y p := add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos hx _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : W ≤ A * x^(c^2+1) / (X x + Y p)^2 := by
    calc
      W = (γ p * dv r p) * r p / (dv r p)^2 := by
        dsimp only [W]
        field_simp
      _ ≤ (B * x^(c^2)) * x / (((X x + Y p) / B)^2) := by
        exact div_le_div₀ (by positivity) (mul_le_mul hLapse hrUpper hr.le (by positivity))
          (by positivity) (pow_le_pow_left₀ (by positivity) hLower 2)
      _ = B^3 * x^(c^2+1) / (X x + Y p)^2 := by
        rw [Real.rpow_add_one hx.ne']
        field_simp
      _ ≤ _ := by gcongr
  refine ⟨hId, hbound x |z.2| (c^2) n ε W (dv φ p) (P z) κ Δγ hx hx1 hz0 hz1
    hwidthz hε.1.le he1 hscale (div_pos (mul_pos hg hr) hrv).le ?_ ?_ ?_ ?_ hId⟩
  · simpa only [X, Y, V, hVeq] using hW
  · have hs' : |dv φ p| ≤ B * (|z.2|^((n : ℝ) - 1) * x^(-1/2:ℝ) + x^(c^2+1)) := by
      simpa only [V, hVeq, neg_div] using hScalar
    exact hs'.trans (mul_le_mul_of_nonneg_right hA₁ (by positivity))
  · simpa only [neg_div] using hP
  · simpa only [κ, a, δm, ← hrb, K] using hk

end CriticalCollapse.Cond
