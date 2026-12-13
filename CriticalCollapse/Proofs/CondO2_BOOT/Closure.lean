module

public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_M2
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapGlobalization

import CriticalCollapse.Proofs.CondO2_MJ.Main
import CriticalCollapse.Proofs.CondO2_ID.Main
import CriticalCollapse.Proofs.CondO2_BOOT.PrescribedLogs
import CriticalCollapse.Proofs.CondO2_BOOT.PrescribedSlope
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BootstrapBoundary
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyChartReadings
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalBootstrapEnergy
import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData Geom DoubleNull MiscBGB O2Chain

set_option autoImplicit false

/-- Close the audited first-strip bootstrap on the common range of the
two logarithmic improvement interfaces. The audited closure supplies the
matching estimates and the four improvements on past subsets. -/
private theorem continuation (h_O2_A3 : Skel.O2_A3) (h_O2_M2 : Skel.O2_M2) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∀ C₀ > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0,
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb
      let β₁ := α + c^2 - 1 - 2 * η
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let L₃ := fun p => |Real.log (γe p / γ p)|
      let L₄ := fun p => |Real.log (dve p) - Real.log (dv p)|
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧
        E₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        L₃ p ≤ M₃ * ε * ell p.1 ∧ L₄ p ≤ M₄ * ε * ell p.1
      (∀ p ∈ S, 0 < partialV D r p ∧ 0 < partialV De re p) →
      (∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve d Λ u)
        L₃ p ≤ C₀ * ε * ell u ∧ L₄ p ≤ C₀ * ε * ell u) →
      (∀ T : Set (ℝ × ℝ), IsBPast S T →
        (∀ u ∈ Icc uIn (uEps ε), (u, vCurve d Λ u) ∈ T) →
        (∀ p ∈ T, bootstrap p) →
        ∀ p ∈ T,
          E₁ (toUV n p) ≤ (M₁ / 2) * ε^2 * |p.1|^β₁ ∧
          E₂ (toUV n p) ≤ (M₂ / 2) * ε^2 * |p.1|^β₂ ∧
          L₃ p ≤ C₀ * ε * ell p.1 ∧ L₄ p ≤ C₀ * ε * ell p.1) →
      ∀ p ∈ S, bootstrap p := by
  intro n hn Λ hΛ c α
  have hn1 : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  obtain ⟨η₃, hη₃, hη₃max, -⟩ := h_O2_A3 n hn Λ hΛ 1 one_pos 0 le_rfl
  obtain ⟨η₄, hη₄, -, -⟩ := h_O2_M2 n hn Λ hΛ 1 one_pos
  refine ⟨min η₃ η₄, lt_min hη₃ hη₄, (min_le_left _ _).trans hη₃max, ?_⟩
  intro η _ C₀ hC₀ Cb₁ hCb₁ Cb₂ hCb₂ M₃ M₄ M₁ M₂
  let cutoff := (curveCoeffEps c Λ 0) ^ (-(1 / (c ^ 2 + 1)))
  have hcutoff : 0 < cutoff := by
    apply Real.rpow_pos_of_pos
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let U := min (1 / 2 : ℝ) (cutoff / 2)
  have hU : 0 < U := lt_min (by norm_num) (half_pos hcutoff)
  have hU₁ : U ≤ 1 / 2 := min_le_left _ _
  have hUcut : |(-U : ℝ)| < cutoff := by
    rw [abs_neg, abs_of_pos hU]
    exact (min_le_right _ _).trans_lt (half_lt_self hcutoff)
  obtain ⟨σ, hσ, hOrder⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' hUcut
  let cap := 1 / (200 * (n : ℝ)^2)
  let E := min σ cap
  have hcap : cap ≤ 1 / 16 := by
    dsimp [cap]
    apply one_div_le_one_div_of_le (by norm_num)
    have hnSq : (16 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hnR, sq_nonneg ((n : ℝ) - 4)]
    linarith
  refine ⟨U, hU, E, lt_min hσ (by dsimp [cap]; positivity), min_le_right _ _, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground _ ε hε d S D Ω r
    De Ωe re φe hSubE hEpsSolution γ γe dv dve Φ E₁ E₂ β₁ β₂ ell L₃ L₄ bootstrap
    hSlope hMatch hImprove
  have hεσ := (lt_of_lt_of_le hε.2 (min_le_left _ _)).trans_le (min_le_left σ cap)
  have hε16 := ((lt_of_lt_of_le hε.2 (min_le_left _ _)).trans_le (min_le_right σ cap)).le.trans hcap
  have hε1 : ε < 1 := hε16.trans_lt (by norm_num)
  have huIn₁ : -1 < uIn := by linarith only [hU₁, huIn.1]
  obtain ⟨huEnd, hEnd⟩ := (bn01_between_iff huIn.2 huIn₁ hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))
  obtain ⟨hd, hWidth⟩ := hOrder ε hε.1 hεσ
  have hWidthIn : |uIn| < (curveCoeffEps c Λ ε) ^ (-(1 / (d ^ 2 + 1))) := by
    apply lt_of_le_of_lt _ hWidth
    rw [abs_of_neg huIn.2, abs_neg, abs_of_pos hU]
    simpa only [neg_neg] using neg_le_neg huIn.1
  let vc := vCurveEps c Λ ε
  have hvc (u : ℝ) : vc u = vCurve d Λ u := firstStrip_epsilon_curve_eq hd u
  have hvEnd : vc (uEps ε) < 0 := vCurveEps_neg c Λ ε _ hΛ hd hEnd
  have hvcMono := (RrChainC.rr64bW_curveStrictMono hΛ hd).monotoneOn
  have hPhysical (p : ℝ × ℝ) :
      p ∈ S ↔ p.1 ∈ Icc uIn (uEps ε) ∧ vc p.1 ≤ p.2 ∧ p.2 ≤ vc (uEps ε) := by
    constructor
    · intro hp
      exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1, hp.2⟩
    · rintro ⟨hu, hlo, hhi⟩
      exact ⟨⟨hu.1, hu.2, hlo, hhi.trans hvEnd.le⟩, hhi⟩
  have hvNeg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 :=
    ((hPhysical p).1 hp).2.2.trans_lt hvEnd
  have hBoundary (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : (u, vc u) ∈ S :=
    (hPhysical _).2 ⟨hu, le_rfl, hvcMono (hu.2.trans hEnd.le) hEnd.le hu.2⟩
  have hSubD : S ⊆ D := by
    intro p hp
    obtain ⟨hu, hlo, _⟩ := (hPhysical p).1 hp
    exact ⟨hu.1, (vCurveEps_gt_u_onInterval hΛ hd huIn.2 hEnd hWidthIn _ hu).le.trans hlo,
      hvNeg p hp⟩
  let K := firstStripCommonDomain n c Λ ε uIn
  let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
  have hImage : toUV n '' S = K := by
    change toUV n '' S = toUV n '' _
    rw [show S = _ from Set.ext hPhysical]
    rfl
  have hK : EpsChainB.firstStripV n c Λ uIn ε = K := hImage
  have hTo (p : ℝ × ℝ) (hp : p ∈ S) : toUV n p ∈ K :=
    hImage ▸ mem_image_of_mem _ hp
  have hInvTo (p : ℝ × ℝ) (hp : p ∈ S) : inv (toUV n p) = p :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hvNeg p hp))
  have hFrom (p : ℝ × ℝ) (hp : p ∈ K) : inv p ∈ S ∧ toUV n (inv p) = p := by
    obtain ⟨q, hq, rfl⟩ := (show p ∈ toUV n '' S from hImage.symm ▸ hp)
    rw [hInvTo q hq]
    exact ⟨hq, rfl⟩
  have hKneg (p : ℝ × ℝ) (hp : p ∈ K) : p.2 < 0 := by
    obtain ⟨q, hq, rfl⟩ := (show p ∈ toUV n '' S from hImage.symm ▸ hp)
    exact b0Vchart_neg (hvNeg q hq)
  have hKP : K ⊆ b0P n uIn V₀ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (show p ∈ toUV n '' S from hImage.symm ▸ hp)
    have hdq := hSubD hq
    exact ⟨hdq.1, hdq.2.1.trans_lt hdq.2.2,
      (b0Vchart_le_iff hn1 (hdq.2.1.trans_lt hdq.2.2) hdq.2.2).2 hdq.2.1,
      (b0Vchart_neg hdq.2.2).le.trans hV₀.le⟩
  have hKdiff := (firstStripCommonDomain_geometry hn hc hΛ hε.1 hε16 huEnd).1
  have hInvDiff : ContDiffOn ℝ 2 inv K := by
    intro p hp
    have hy := (hKneg p hp).ne
    have hb : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => b0vOfV n q.2) p :=
      ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hy).ne').comp p
      (contDiffAt_snd.abs hy)).neg
    exact (contDiffAt_fst.prodMk hb).contDiffWithinAt
  have hMapE : MapsTo inv K De := fun p hp => hSubE (hFrom p hp).1
  have hPhi : ContDiffOn ℝ 2 Φ K := hEpsSolution.2.2.2.2.1.comp hInvDiff hMapE
  have hScaled : ContDiffOn ℝ 2 (fun q => (1 - ε) * φb q) K :=
    contDiffOn_const.mul ((hBackground.2.2.2.2.1.of_le (by norm_num)).mono hKP)
  let P := differenceV K n ε Φ (fun q => (1 - ε) * φb q)
  let Q := differenceU K Φ (fun q => (1 - ε) * φb q)
  have hFactor : ContinuousOn (fun p : ℝ × ℝ => vEpsFactor n ε p.2) K := by
    have hAbs : ContinuousOn (fun p : ℝ × ℝ => |b0vOfV n p.2|) K :=
      (continuous_snd.abs.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 2 * (n : ℝ)))).neg.continuousOn.abs
    unfold vEpsFactor
    exact continuousOn_const.mul (hAbs.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (b0vOfV_neg (hKneg p hp)).ne).ne'))
  have hP : ContinuousOn P K :=
    (hFactor.mul (contDiffOn_partialV (n := 1) hPhi hKdiff).continuousOn).sub
      (contDiffOn_partialV (n := 1) hScaled hKdiff).continuousOn
  have hQ : ContinuousOn Q K :=
    (contDiffOn_partialU (n := 1) hPhi hKdiff).continuousOn.sub
      (contDiffOn_partialU (n := 1) hScaled hKdiff).continuousOn
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBackground).1
  have hR : ContinuousOn (partialV D r) S :=
    (contDiffOn_partialV (n := 3) hPaper.2.2.2.1 hPaper.2.1).continuousOn.mono hSubD
  have hRe : ContinuousOn (partialV De re) S :=
    (contDiffOn_partialV (n := 2) hEpsSolution.2.2.2.1 hEpsSolution.2.1).continuousOn.mono hSubE
  have hγ : ContinuousOn γ S :=
    (hPaper.2.2.1.continuousOn.mono hSubD).div hR (fun p hp => (hSlope p hp).1.ne')
  have hγe : ContinuousOn γe S :=
    (hEpsSolution.2.2.1.continuousOn.mono hSubE).div hRe (fun p hp => (hSlope p hp).2.ne')
  have hγpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < γ p :=
    div_pos (hPaper.2.2.2.2.2.1 p (hSubD hp)) (hSlope p hp).1
  have hγepos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < γe p :=
    div_pos (hEpsSolution.2.2.2.2.2.1 p (hSubE hp)) (hSlope p hp).2
  let logGamma := fun p => Real.log (γe p / γ p)
  let logRadius := fun p => Real.log (dve p) - Real.log (dv p)
  have hLogGamma : ContinuousOn (logGamma ∘ inv) K :=
    ((hγe.div hγ (fun p hp => (hγpos p hp).ne')).log
      (fun p hp => (div_pos (hγepos p hp) (hγpos p hp)).ne')).comp
        hInvDiff.continuousOn (fun p hp => (hFrom p hp).1)
  have hIndex : 0 < RrChainC.firstStripIndex c ε :=
    (o2C2w_logChartRatio n hn c ε hc hε.1.le hε1.le).1
  have hJacCont (m q : ℝ) : ContinuousOn (fun p : ℝ × ℝ => 2 * m * |p.2| ^ q) S :=
    continuousOn_const.mul (continuousOn_snd.abs.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (hvNeg p hp).ne).ne'))
  have hJacPos (p : ℝ × ℝ) (hp : p ∈ S) (m q : ℝ) (hm : 0 < m) :
      0 < 2 * m * |p.2| ^ q :=
    mul_pos (mul_pos two_pos hm) (Real.rpow_pos_of_pos (abs_pos.mpr (hvNeg p hp).ne) _)
  have hLogRadius : ContinuousOn (logRadius ∘ inv) K := by
    apply ContinuousOn.comp _ hInvDiff.continuousOn (fun p hp => (hFrom p hp).1)
    exact ((hJacCont _ _ |>.mul hRe).log (fun p hp =>
      (mul_pos (hJacPos p hp _ _ hIndex) (hSlope p hp).2).ne')).sub
      ((hJacCont _ _ |>.mul hR).log (fun p hp =>
        (mul_pos (hJacPos p hp _ _ (by linarith)) (hSlope p hp).1).ne'))
  have hEll (p : ℝ × ℝ) (hp : p ∈ S) : 0 < ell p.1 := by
    have hu := ((hPhysical p).1 hp).1
    have hneg := hu.2.trans_lt hEnd
    have habs : |p.1| ≤ 1 := by rw [abs_of_neg hneg]; linarith only [hu.1, huIn₁]
    have hlog := Real.log_nonneg ((one_le_div (abs_pos.mpr hneg.ne)).2 habs)
    dsimp [ell]
    linarith
  have hInit (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      L₃ (u, vc u) < M₃ * ε * ell u ∧ L₄ (u, vc u) < M₄ * ε * ell u := by
    have h := hMatch u hu
    rw [← hvc u] at h
    have hpos : 0 < C₀ * ε * ell u := mul_pos (mul_pos hC₀ hε.1) (hEll _ (hBoundary u hu))
    have hlt : C₀ * ε * ell u < 2 * C₀ * ε * ell u := by linarith
    exact ⟨h.1.trans_lt hlt, h.2.trans_lt hlt⟩
  -- Both energy integrals have coincident endpoints on the matching curve.
  have hCurveBoot (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : bootstrap (u, vc u) := by
    have hInvCurve : uCurve (cEps c ε) Λ (b0vOfV n (b0Vchart n (vc u))) = u := by
      rw [b0vOfV_b0Vchart hn (hvNeg _ (hBoundary u hu)), hvc u]
      exact Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ (hu.2.trans_lt hEnd)
    have hE₁ : E₁ (toUV n (u, vc u)) = 0 := by
      dsimp only [E₁, EpsChainB.differenceEnergyV, toUV]
      rw [hInvCurve, show coordV n (vCurveEps c Λ ε u) = b0Vchart n (vc u) from rfl,
        intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
    have hE₂ : E₂ (toUV n (u, vc u)) = 0 := by
      dsimp only [E₂, EpsChainB.differenceEnergyU, toUV]
      rw [hInvCurve, intervalIntegral.integral_same]
    obtain ⟨h₃, h₄⟩ := hInit u hu
    change _ ∧ _ ∧ _ ∧ _
    exact ⟨hE₁.trans_le (by dsimp [M₁]; positivity), hE₂.trans_le (by dsimp [M₂]; positivity),
      h₃.le, h₄.le⟩
  let B₁ := fun p : ℝ × ℝ => E₁ p
  let B₂ := fun p : ℝ × ℝ => E₂ p
  have hEnergy₁ (p : ℝ × ℝ) : B₁ p =
      (∫ V in b0Vchart n (vCurveEps c Λ ε p.1)..p.2, (P (p.1, V))^2) +
        (∫ u in p.1..uCurve (cEps c ε) Λ (b0vOfV n p.2),
          ∫ V in b0Vchart n (vCurveEps c Λ ε u)..p.2, |u|⁻¹ * (P (u, V))^2) := by
    simp only [B₁, E₁, EpsChainB.differenceEnergyV, P, hK, sq_abs]
    rfl
  have hEnergy₂ (p : ℝ × ℝ) : B₂ p =
      ∫ u in p.1..uCurve (cEps c ε) Λ (b0vOfV n p.2), |u|^(c ^ 2) * (Q (u, p.2))^2 := by
    simp only [B₂, E₂, EpsChainB.differenceEnergyU, Q, hK, sq_abs]
  have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 < M₂ := by dsimp [M₂]; positivity
  let K₁ := fun p : ℝ × ℝ => M₁ * ε^2 * |p.1|^β₁
  let K₂ := fun p : ℝ × ℝ => M₂ * ε^2 * |p.1|^β₂
  let Klog := fun p : ℝ × ℝ => 2 * C₀ * ε * ell p.1
  let G₃ := fun p => |(logGamma ∘ inv) p|
  let G₄ := fun p => |(logRadius ∘ inv) p|
  have hAll :
      (∀ p ∈ K, p.2 = b0Vchart n (vc p.1) → G₃ p < Klog p ∧ G₄ p < Klog p) →
      (∀ p ∈ K, (∀ q ∈ K, p.1 ≤ q.1 → q.2 ≤ p.2 →
        B₁ q ≤ K₁ q ∧ B₂ q ≤ K₂ q ∧ G₃ q ≤ Klog q ∧ G₄ q ≤ Klog q) →
        B₁ p < K₁ p ∧ B₂ p < K₂ p ∧ G₃ p < Klog p ∧ G₄ p < Klog p) →
      ∀ p ∈ K, B₁ p ≤ K₁ p ∧ B₂ p ≤ K₂ p ∧ G₃ p ≤ Klog p ∧ G₄ p ≤ Klog p := by
    simpa only [hEnergy₁, hEnergy₂] using
      (firstStrip_globalize_bootstrap (c := c) (a := c ^ 2) (d1 := β₁) (d2 := β₂)
        hn hΛ hε.1 hd huIn₁.le hM₁ hM₂ hC₀ hP hQ hLogGamma hLogRadius)
  have hTransfer (p : ℝ × ℝ) (hp : p ∈ S) :
      bootstrap p ↔
        B₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧ B₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        |(logGamma ∘ inv) (toUV n p)| ≤ M₃ * ε * ell p.1 ∧
        |(logRadius ∘ inv) (toUV n p)| ≤ M₄ * ε * ell p.1 := by
    simp only [Function.comp_apply, hInvTo p hp]
    rfl
  have hInitK (p : ℝ × ℝ) (hp : p ∈ K) (hvcP : p.2 = b0Vchart n (vc p.1)) :
      |(logGamma ∘ inv) p| < 2 * C₀ * ε * ell p.1 ∧
      |(logRadius ∘ inv) p| < 2 * C₀ * ε * ell p.1 := by
    have hu := ((firstStripCommonDomain_iff hn1 hΛ hε.1 hd p).mp hp).1
    have hEq : inv p = (p.1, vc p.1) := by
      refine Prod.ext rfl ?_
      change b0vOfV n p.2 = vc p.1
      rw [hvcP, b0vOfV_b0Vchart hn (hvNeg _ (hBoundary p.1 hu))]
    simpa only [Function.comp_apply, hEq] using hInit p.1 hu
  refine fun p hp => (hTransfer p hp).2 (hAll hInitK ?_ _ (hTo p hp))
  intro k hk hPast
  obtain ⟨hp, hChart⟩ := hFrom k hk
  let p := inv k
  -- The improvement applies to a past set containing the entire matching
  -- curve. The past of a matching point within the strip stays on the curve.
  let T := {q ∈ S | bLe q p ∨ q.2 = vc q.1}
  have hTPast : IsBPast S T := by
    refine ⟨fun q hq => hq.1, ?_⟩
    intro z hz q hq hqz
    refine ⟨hq, ?_⟩
    rcases hz.2 with hzPast | hzCurve
    · exact Or.inl ⟨hzPast.1.trans hqz.1, hqz.2.trans hzPast.2⟩
    · apply Or.inr
      have hqG := (hPhysical q).1 hq
      have hzG := (hPhysical z).1 hz.1
      have hmono := hvcMono (hzG.1.2.trans hEnd.le) (hqG.1.2.trans hEnd.le) hqz.1
      exact le_antisymm (hqz.2.trans (hzCurve.le.trans hmono)) hqG.2.1
  have hTBoundary (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : (u, vCurve d Λ u) ∈ T := by
    rw [← hvc u]
    exact ⟨hBoundary u hu, Or.inr rfl⟩
  have hTBoot (q : ℝ × ℝ) (hq : q ∈ T) : bootstrap q := by
    rcases hq.2 with hqp | hqCurve
    · apply (hTransfer q hq.1).2
      have hv := (b0Vchart_le_iff hn1 (hvNeg q hq.1) (hvNeg p hp)).2 hqp.2
      rw [show b0Vchart n p.2 = k.2 from congrArg Prod.snd hChart] at hv
      exact hPast (toUV n q) (hTo q hq.1) hqp.1 hv
    · have h := hCurveBoot q.1 ((hPhysical q).1 hq.1).1
      rwa [← hqCurve, Prod.mk.eta] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hImprove T hTPast hTBoundary hTBoot p
    ⟨hp, Or.inl ⟨le_rfl, le_rfl⟩⟩
  have hAbsPos : 0 < |p.1| := abs_pos.mpr (((hPhysical p).1 hp).1.2.trans_lt hEnd).ne
  have strictHalf (M β : ℝ) (hM : 0 < M) :
      (M / 2) * ε^2 * |p.1|^β < M * ε^2 * |p.1|^β :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self hM) (sq_pos_of_pos hε.1))
      (Real.rpow_pos_of_pos hAbsPos _)
  have hlog : C₀ * ε * ell p.1 < 2 * C₀ * ε * ell p.1 := by
    have := mul_pos (mul_pos hC₀ hε.1) (hEll p hp)
    linarith
  have hStrict :
      B₁ (toUV n p) < K₁ (toUV n p) ∧ B₂ (toUV n p) < K₂ (toUV n p) ∧
      G₃ (toUV n p) < Klog (toUV n p) ∧ G₄ (toUV n p) < Klog (toUV n p) := by
    change E₁ (toUV n p) < M₁ * ε^2 * |p.1|^β₁ ∧
      E₂ (toUV n p) < M₂ * ε^2 * |p.1|^β₂ ∧
      L₃ (inv (toUV n p)) < 2 * C₀ * ε * ell p.1 ∧
      L₄ (inv (toUV n p)) < 2 * C₀ * ε * ell p.1
    rw [hInvTo p hp]
    exact ⟨h₁.trans_lt (strictHalf M₁ β₁ hM₁), h₂.trans_lt (strictHalf M₂ β₂ hM₂),
      h₃.trans_lt hlog, h₄.trans_lt hlog⟩
  exact hChart ▸ hStrict

/-- At the weak exponents of the audited difference interface, only the
two energy improvements on relative pasts are required for whole-strip closure. -/
private theorem weakBootstrap (a3 : Skel.O2_A3) (m2 : Skel.O2_M2) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∃ C₀ > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0,
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        let I := NCData.regionIEps uIn (uEps ε) c Λ ε
        uIn ≤ uEps ε → S ⊆ De → I ⊆ De → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let L₃ := fun p => |Real.log (γe p / γ p)|
      let L₄ := fun p => |Real.log (dve p) - Real.log (dv p)|
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧
        E₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        L₃ p ≤ M₃ * ε * ell p.1 ∧ L₄ p ≤ M₄ * ε * ell p.1
      (∀ p ∈ S, 0 < partialV De re p) →
      (∀ T : Set (ℝ × ℝ), IsBPast S T →
        (∀ u ∈ Icc uIn (uEps ε), (u, vCurve d Λ u) ∈ T) →
        (∀ p ∈ T, bootstrap p) →
        ∀ p ∈ T,
          E₁ (toUV n p) ≤ (M₁ / 2) * ε^2 * |p.1|^β₁ ∧
          E₂ (toUV n p) ≤ (M₂ / 2) * ε^2 * |p.1|^β₂) →
      ∀ p ∈ S, bootstrap p := by
  intro n hn Λ hΛ c α
  have ids := o2Id_firstStripIdentities
  have mj := O2_MJ_of_skel ids (O2_J2_of_skel (BG_CEPS_JQ_of_skel ids) ids)
  obtain ⟨ηL,hηL,hcap,HL⟩ := O2Boot.firstStrip_prescribedLogImprovement a3 m2 mj n hn Λ hΛ
  obtain ⟨ηB,hηB,_,HB⟩ := continuation a3 m2 n hn Λ hΛ
  obtain ⟨Cb,hCb,Ub,hUb,Eb,hEb,Hb⟩ := firstStrip_prescribedBootstrapBoundary hn hΛ
  obtain ⟨_,_,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  refine ⟨min ηL ηB,lt_min hηL hηB,(min_le_left _ _).trans hcap,?_⟩
  intro η hη θ
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθη : 2*θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hn',hη.1,mul_nonneg hη.1.le (sub_nonneg.mpr hn')])
  have exponent : 2*(2*θ) = 4*θ := by ring
  obtain ⟨Cl,hCl,logRows⟩ := HL (2*θ) ⟨by positivity,hθη.trans (hη.2.trans (min_le_left _ _))⟩
  let C₀ := max Cb Cl
  have hC₀ := hCb.trans_le (le_max_left Cb Cl)
  refine ⟨C₀,hC₀,?_⟩
  intro C₁ hC₁ C₂ hC₂ M₃ M₄ M₁ M₂
  obtain ⟨UL,hUL,EL,hEL,readL⟩ := logRows M₁ M₂ M₃ M₄ (by dsimp [M₁]; positivity)
    (by dsimp [M₂]; positivity) (by dsimp [M₃]; positivity) (by dsimp [M₄]; positivity)
  obtain ⟨UB,hUB,EB,hEB,hcapE,readB⟩ := HB (2*θ)
    ⟨by positivity,hθη.trans (hη.2.trans (min_le_right _ _))⟩ C₀ hC₀ C₁ hC₁ C₂ hC₂
  let U := min Ub (min UA (min UL UB))
  let E := min Eb (min EA (min EL EB))
  refine ⟨U,lt_min hUb (lt_min hUA (lt_min hUL hUB)),E,lt_min hEb (lt_min hEA (lt_min hEL hEB)),
    (show E ≤ EB by simp [E,min_le_iff]).trans hcapE,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d S D Ω r De Ωe re φe I ht hSD hID hDB hse hce hci htr
    γ γe dv dve Φ E₁ E₂ β₁ β₂ ell L₃ L₄ boot hpos henergy
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have bdy := Hb a (cone (min_le_left _ _)) V₀ hV Ωb rb φb hs hc ε (cut (min_le_left _ _))
    De Ωe re φe hID hse hci (fun v hv => htr v ⟨ht,le_rfl,hv⟩)
  have bg := HA a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (by simp [E,min_le_iff])⟩
  have logs := readL a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe ht hSD hID hDB hse hce hci htr hpos
  have close := readB a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe hSD (LocRi191.gtContU_solution_two hse)
  simp only [exponent] at close logs
  apply close (fun p hp => ⟨(bg p hp).2.1,hpos p hp⟩)
  · intro u hu
    obtain ⟨h₃,h₄⟩ := bdy u hu
    have hell : 0 ≤ ell u := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h₃) (mul_pos hCb he.1)
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cb Cl) he.1.le) hell
    exact ⟨h₃.trans hw,h₄.trans hw⟩
  · intro T hT hcurve hboot p hp
    obtain ⟨h₃,h₄⟩ := logs T hT hcurve hboot p hp
    have hell : 0 ≤ ell p.1 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h₃) (mul_pos hCl he.1)
    have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Cb Cl) he.1.le) hell
    exact ⟨(henergy T hT hcurve hboot p hp).1,(henergy T hT hcurve hboot p hp).2,h₃.trans hw,h₄.trans hw⟩

open Set B0 B0x287 Elem Geom O2Chain NCData MiscBGB RiiEps EpsChainB

/-- Proposition 6.4, lines 2574–2582. The energy and logarithmic
bootstraps close on the same mixed solution that carries the frozen data. -/
private theorem mixedBootstrap (a3 : Skel.O2_A3) (m2 : Skel.O2_M2) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∃ C₀ > 0, ∃ Cb₁ > 0, ∃ Cb₂ > 0,
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let I := NCData.regionIEps uIn (uEps ε) c Λ ε
      let De := I ∪ S
      ∀ Ωe re φe : ℝ × ℝ → ℝ, uIn < uEps ε → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let L₃ := fun p => |Real.log (γe p / γ p)|
      let L₄ := fun p => |Real.log (dve p) - Real.log (dv p)|
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧
        E₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        L₃ p ≤ M₃ * ε * ell p.1 ∧ L₄ p ≤ M₄ * ε * ell p.1
      (∀ p ∈ S, 0 < partialV De re p) →
      ∀ p ∈ S, bootstrap p := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hcap,H⟩ := weakBootstrap a3 m2 n hn Λ hΛ
  refine ⟨min η₀ 1,lt_min hη₀ one_pos,(min_le_left _ _).trans hcap,?_⟩
  intro η hη θ
  have hη1 := hη.2.trans (min_le_right _ _)
  obtain ⟨C₀,hC₀,HC⟩ := H η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩
  obtain ⟨UM,hUM,EM,hEM,C,hC,HM⟩ := firstStrip_prescribedMatchingAndEnergyData hn hΛ ⟨hη.1,hη1⟩
  obtain ⟨B₁,hB₁,B₂,hB₂,HE⟩ := RrChainE.rr64c1_physicalEnergyOnBootstrapPast hn hΛ hη.1 hη1 hC.le hC.le
  refine ⟨C₀,hC₀,B₁,hB₁,B₂,hB₂,?_⟩
  intro M₃ M₄ M₁ M₂
  obtain ⟨UC,hUC,EC,hEC,hcapE,close⟩ := HC B₁ hB₁ B₂ hB₂
  obtain ⟨UE,hUE,EE,hEE,energy⟩ := HE (M₃ := M₃) (M₄ := M₄) (by dsimp [M₃]; positivity)
    (by dsimp [M₄]; positivity)
  obtain ⟨_,_,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  let U := min (bgSourceCutoff hn hΛ) (min UM (min UE (min UA UC)))
  let E := min (1/16) (min EM (min EE (min EA EC)))
  refine ⟨U,lt_min (bgSourceCutoff_pos hn hΛ) (lt_min hUM (lt_min hUE.1 (lt_min hUA hUC))),
    E,lt_min (by norm_num) (lt_min hEM (lt_min hEE (lt_min hEA hEC))),
    (show E ≤ EC by simp [E,min_le_iff]).trans hcapE,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d S D Ω r I De Ωe re φe ht hDB hse hce hci htr
    γ γe dv dve Φ E₁ E₂ β₁ β₂ ell L₃ L₄ boot hpos
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have he16 := (he.2.trans_le (min_le_left _ _)).le.trans (min_le_left (1/16) _)
  have he1 : ε < 1 := he16.trans_lt (by norm_num)
  have hcan := cone (min_le_left _ _)
  have bg := HA a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (by simp [E,min_le_iff])⟩
  let r₀ := bgSourceRadius hn hΛ a
  let φ₀ := bgSourceScalar hn hΛ a
  let Ω₀ := bgSourceLapse hn hΛ a
  have can := bgSource_solution hn hΛ a hcan
  have idB := Prio12.rr64A_standingBackgroundNegative hn hΛ hcan hV hs hc
  have M := HM a (cone (by simp [U,min_le_iff])) Ω₀ r₀ φ₀ (can.1 3 (by decide)) can.2.1 ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe subset_union_left hse hce (fun v hv => by
      have h := idB _ (hDB (Or.inl hv))
      exact ⟨(htr v hv).1.trans h.2.1,(htr v hv).2.trans (congrArg ((1-ε)*·) h.2.2)⟩)
  let t := uEps ε
  let vc := vCurveEps c Λ ε
  let Sr := {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ vc p.1 ≤ p.2 ∧ p.2 ≤ vc t}
  have hd : d ≠ 0 := mul_ne_zero (sub_pos.mpr he1).ne' (b0Par_c_pos n hn).ne'
  have hw := vCurveEps_neg c Λ ε t hΛ hd (uEps_neg he.1)
  have hS : Sr = S := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hw.le⟩,hp.2.2⟩
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩
  have hDe : I ∪ Sr = De := congrArg (I ∪ ·) hS
  have read := firstStrip_energyChartReadings hn hΛ hcan he.1 he16 ht hV hs hc Ωe re φe
    (hDe.symm ▸ hDB) (hDe.symm ▸ hse)
  obtain ⟨hUT,hφe,hφb,heq,chart⟩ := read
  let T := firstStripSourceDomain n Λ a ε
  let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
  have values := firstStrip_differenceEnergies_of_backgroundEq (φe := Φ) (φb := φb)
    (φsource := φ₀ ∘ inv) hn hΛ he.1 he1 hUT hφe hφb heq
  have hα : alphaC c / (2*c^2) = (c^2+1)/2 := by
    have hne : c ≠ 0 := (b0Par_c_pos n hn).ne'
    unfold alphaC
    field_simp
  change alphaC (b0c n) / (2*(b0c n)^2) = ((b0c n)^2+1)/2 at hα
  have hE := energy (uIn := a) (eps := ε) (OIE := Ωe) (rE := re) (phiE := φe) he.1
    ((he.2.trans_le (min_le_left _ _)).le.trans (by simp [E,min_le_iff]))
    (he.2.trans_le (min_le_right _ _)) ht (by
      rw [abs_of_neg ha.2]
      exact neg_le.mp (cone (Z := UE) (by simp [U,min_le_iff])).1)
    (hDe.symm ▸ hse) (fun p hp => hDe.symm ▸ hpos p (hS ▸ hp))
    M.1.1 (fun u hu => by
      have hm := M.1.2 u hu
      rw [hα] at hm
      simpa only [alphaC,φ₀] using hm)
  apply close a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
    (cut (by simp [E,min_le_iff])) De Ωe re φe ht.le subset_union_right subset_union_left
    hDB hse hce hci htr hpos
  intro A hA _ hboot p hp
  have hPast := firstStrip_bootstrapPast_toUV hn hΛ he.1 he1 hA
  have hηα : (c^2)^2 + 2*c^2-1-4*θ = β₁ := by dsimp [β₁,α,alphaC]; ring
  have hlog := hE (toUV n '' A) hPast (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := hz
    have hxS : x ∈ Sr := hS.symm ▸ hA.1 hx
    obtain ⟨hg₁,hg₂,hd₁,hd₂⟩ := chart x hxS
    rw [hDe] at hg₁ hd₁
    obtain ⟨_,_,h₃,h₄⟩ := hboot x hx
    change |Real.log _ - Real.log _| ≤ _ ∧ |Real.log _ - Real.log _| ≤ _
    rw [hg₁,hg₂,hd₁,hd₂]
    have hpB := hDB (Or.inr (hA.1 hx))
    have hrv : 0 < partialV D r x := (bg x (hA.1 hx)).2.1
    have hγ : 0 < γ x := div_pos ((B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1.2.2.2.2.2.1 x hpB) hrv
    have hγe : 0 < γe x := div_pos (hse.2.2.2.2.2.1 x (Or.inr (hA.1 hx))) (hpos x (hA.1 hx))
    change |Real.log (γe x / γ x)| ≤ M₃ * ε * ell x.1 at h₃
    rw [Real.log_div hγe.ne' hγ.ne'] at h₃
    exact ⟨h₃,h₄⟩)
  have hb := hlog (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := hz
    have hq := hPast.1 (mem_image_of_mem (toUV n) hx)
    obtain ⟨v₁,v₂⟩ := values _ hq
    have b := hboot x hx
    have b₁ : E₁ (toUV n x) ≤ M₁ * ε^2 * |x.1|^β₁ := b.1
    have b₂ : E₂ (toUV n x) ≤ M₂ * ε^2 * |x.1|^β₂ := b.2.1
    rw [← hηα] at b₁
    exact ⟨v₁.symm.le.trans b₁,v₂.symm.le.trans b₂⟩) (toUV n p) (mem_image_of_mem _ hp)
  obtain ⟨v₁,v₂⟩ := values _ (hPast.1 (mem_image_of_mem _ hp))
  have b₁ := v₁.le.trans hb.2.1
  have b₂ := v₂.le.trans hb.2.2.1
  change E₁ (toUV n p) ≤ M₁/2*ε^2*|p.1|^((c^2)^2+2*c^2-1-4*θ) at b₁
  rw [hηα] at b₁
  exact ⟨b₁,b₂⟩

/-- Graph node O2-BOOT (RR-O2 §6.3). Restrict the prescribed
ambient solution to the mixed domain for RR-64-C1 and transfer the closed
bounds back through the within-domain derivative equalities. -/
theorem O2_BOOT_of_skel (h_O2_A3 : Skel.O2_A3) (h_O2_M2 : Skel.O2_M2) : Skel.O2_BOOT := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hcap,H⟩ := mixedBootstrap h_O2_A3 h_O2_M2 n hn Λ hΛ
  obtain ⟨Us,hUs,Es,hEs,geometry⟩ := firstStrip_prescribedGeometry_slope hn hΛ
  obtain ⟨Ug,hUg,_⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  refine ⟨η₀,hη₀,hcap,?_⟩
  intro η hη
  obtain ⟨C₀,hC₀,B₁,hB₁,B₂,hB₂,U,hU,E,hE,hlim,closed⟩ := H η hη
  refine ⟨C₀,hC₀,B₁,hB₁,B₂,hB₂,min (min Ug U) Us,lt_min (lt_min hUg.1 hU) hUs,
    min E Es,lt_min hE hEs,(min_le_left _ _).trans hlim,?_⟩
  intro a haAll V₀ hV Ωb rb φb hs hc ε heAll d S D Ω r De Ωe re φe I hSD hID hse hci htr
    γ γe dv dve Φ E₁ E₂ β₁ β₂ ell L₃ L₄ boot p hp
  obtain ⟨hat,hDB,sol,center,_,hpos⟩ :=
    (geometry a ⟨(neg_le_neg (min_le_right _ _)).trans haAll.1, haAll.2⟩
      V₀ hV Ωb rb φb hs hc ε ⟨heAll.1, heAll.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩).2
      De Ωe re φe hSD hID hse hci htr
  have ha : a ∈ Ico (-(min Ug U)) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans haAll.1, haAll.2⟩
  have he : ε ∈ Ioo 0 (min E (eps1 a)) :=
    ⟨heAll.1, heAll.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have cone {Z : ℝ} (h : min Ug U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have slope (q : ℝ × ℝ) (hq : q ∈ S) : partialV (I ∪ S) re q = partialV De re q :=
    Model2.partialV_subset (union_subset hID hSD) sol.2.1 (Or.inr hq)
      (hse.2.2.2.1.differentiableOn (by norm_num) _ (hSD hq))
  obtain ⟨vrow,urow,grow,drow⟩ := closed a (cone (min_le_right _ _)) V₀ hV Ωb rb φb hs hc
    ε he Ωe re φe hat hDB sol center hci htr
    (fun q hq => (slope q hq).symm ▸ hpos q hq) p hp
  have hp0 := hp.1.2.1.trans_lt (uEps_neg he.1)
  have hx : 0 < |p.1| := abs_pos.mpr hp0.ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp0]
    linarith only [hp.1.1,(cone (min_le_left _ _)).1,hUg.2]
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hηloss : 4*(η/(40*(n:ℝ))) ≤ 2*η := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hnR hη.1.le, hη.1])
  refine ⟨vrow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (sub_le_sub_left hηloss _)) (by positivity)),
    urow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 (sub_le_sub_left hηloss _)) (by positivity)),?_,?_⟩
  · change |Real.log ((Ωe p / partialV (I ∪ S) re p) / γ p)| ≤ 2*C₀*ε*ell p.1 at grow
    rw [slope p hp] at grow
    exact grow
  · change |Real.log (2*RrChainC.firstStripIndex c ε*|p.2|^(d^2)*partialV (I ∪ S) re p) -
        Real.log (dv p)| ≤ 2*C₀*ε*ell p.1 at drow
    rw [slope p hp] at drow
    exact drow

end CriticalCollapse.Cond
