module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.RiEps.PrescribedBackgroundRestriction

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem GammaCe NCData Ri211 RiEps RrChainA RrChainB Rrx294

set_option autoImplicit false

/-- Comparing the logarithms of the two curve powers gives inclusion in the
original strip, uniformly as the two exponents approach each other. -/
private theorem epsilonRegion_subset_original {c Λ ε uIn : ℝ}
    (hΛ : Λ < 0) (hc₀ : (7/8 : ℝ) ≤ c^2) (hc₁ : c^2 < 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1/16)
    (huIn : -Real.exp (-2 * |Real.log (|Λ| / 2)|) ≤ uIn) :
    regionIEps uIn (uEps ε) c Λ ε ⊆ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  intro p hp
  let A := Real.log (|Λ| / 2)
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg hε)
  have huAbs : 0 < |p.1| := abs_pos.mpr hu.ne
  have hsmall : |p.1| ≤ Real.exp (-2 * |A|) := by
    rw [abs_of_neg hu]
    linarith only [huIn, hp.1]
  have hlog := (Real.log_le_log huAbs hsmall).trans_eq (Real.log_exp _)
  obtain ⟨_, _, _, hd₀, hd₁, _⟩ := rrP_parameterShifts hc₀ hc₁ hε.le hε₁
  have hc : 0 < c^2 := by linarith only [hc₀]
  have hd : 0 < (cEps c ε)^2 := by linarith only [hd₀]
  have hprod : (1/2 : ℝ) ≤ c^2 * (cEps c ε)^2 :=
    (by norm_num : (1/2 : ℝ) ≤ (7/8) * (3/4)).trans
      (mul_le_mul hc₀ hd₀.le (by norm_num) hc.le)
  have hratio : -2 * |A| ≤ A / (c^2 * (cEps c ε)^2) := by
    apply (le_div_iff₀ (mul_pos hc hd)).2
    nlinarith only [mul_nonneg (abs_nonneg A) (sub_nonneg.mpr hprod), neg_abs_le A]
  have hcoeffLog (t : ℝ) (ht : 0 < (cEps c t)^2) :
      Real.log (curveCoeffEps c Λ t) = -2 * Real.log 4 + A / (cEps c t)^2 := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    unfold curveCoeffEps zEps
    simp only [Real.rpow_eq_pow]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
      (Real.rpow_pos_of_pos hL _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow hL]
    dsimp only [A]
    rw [Real.log_div hL.ne' (by norm_num), h4]
    field_simp [ht.ne']
    ring
  have hcAtZero : cEps c 0 = c := by simp [cEps]
  have hcoef : curveCoeffEps c Λ 0 * |p.1|^(c^2+2) ≤
      curveCoeffEps c Λ ε * |p.1|^((cEps c ε)^2+2) := by
    apply (Real.log_le_log_iff
      (mul_pos (rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos huAbs _))
      (mul_pos (rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos huAbs _))).mp
    rw [Real.log_mul (rrP_curveCoefficient_pos hΛ).ne' (Real.rpow_pos_of_pos huAbs _).ne',
      Real.log_mul (rrP_curveCoefficient_pos hΛ).ne' (Real.rpow_pos_of_pos huAbs _).ne',
      Real.log_rpow huAbs, Real.log_rpow huAbs,
      hcoeffLog 0 (hcAtZero.symm ▸ hc), hcoeffLog ε hd, hcAtZero]
    have hquot (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
        A / y - A / x = (x-y) * (A / (x*y)) := by
      field_simp
    have H := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr (hlog.trans hratio))
    nlinarith only [H, hquot _ _ hc.ne' hd.ne']
  have hv := hp.2.2.2
  rw [rrP_curveFormula (sq_pos_iff.mp hd)] at hv
  exact ⟨hp.1, hu, hp.2.2.1, hv.trans (neg_le_neg hcoef)⟩

private theorem background_fields_eq {c Λ uIn K K' : ℝ} (hΛ : Λ < 0)
    (hK : 0 < K) (hK' : 0 < K')
    {O r f O' r' f' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (regionK (c^2) K uIn) O r f)
    (ht : IsDoubleNullSolution 3 Λ (regionK (c^2) K' uIn) O' r' f')
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f)
    (hd' : HasCenterData (regionK (c^2) K' uIn) (phiCenterLog c) O' r' f')
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) (hp' : p ∈ regionK (c^2) K' uIn) :
    O p = O' p ∧ r p = r' p ∧ f p = f' p := by
  rcases hp.2.2.1.lt_or_eq with hOff | hAxis
  · obtain ⟨hFields, hRadius⟩ :=
      backgroundRegionI_jets_eq_on_overlap hΛ hK hK' hs ht hd hd' p hp hp' hOff
    obtain ⟨hO, hf⟩ := hFields 0 (by decide)
    exact ⟨by simpa using congrArg (fun F => F 0) hO,
      by simpa using congrArg (fun F => F 0) (hRadius 0 (by decide)),
      by simpa using congrArg (fun F => F 0) hf⟩
  · have h := hd.2 p hp hAxis
    have h' := hd'.2 p hp' hAxis
    exact ⟨h.2.2.2.2.1.trans h'.2.2.2.2.1.symm, ((hd.1 p hp).2.mpr hAxis).trans
      ((hd'.1 p hp').2.mpr hAxis).symm, h.2.1.trans h'.2.1.symm⟩

private theorem deltaEnergy_congr_on_triangle {D : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {a : ℝ} {p : ℝ × ℝ}
    (hfg : EqOn f g D) (htri : deltaTriangle a p ⊆ D)
    (huv : p.1 ≤ p.2) (hua : p.1 ≤ a) :
    deltaEnergy D f a p = deltaEnergy D g a p := by
  unfold deltaEnergy
  congr 1
  · apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le huv] at hv
    have hvD : (p.1, v) ∈ D := htri ⟨le_rfl, hua, hv.1, hv.2⟩
    exact congrArg (· ^ 2) (DoubleNull.partialV_congr hfg hvD)
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (le_min huv hua)] at hu
    have huD : (u, p.2) ∈ D :=
      htri ⟨hu.1, hu.2.trans (min_le_right _ _), hu.2.trans (min_le_left _ _), le_rfl⟩
    exact congrArg (· ^ 2) (DoubleNull.partialU_congr hfg huD)

/-- Proposition 6.3, energy and metric estimates on every prescribed Region I development. -/
theorem P_region_i_epsilon_proposition_c2_difference_bootstrap_of_skel
    (h_P_region_i_epsilon_proposition_existence_and_weighted_c3 :
      Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3) :
    Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap := by
  intro n hn Λ hΛ
  obtain ⟨U₃, hU₃, e₃, he₃, heCap, _⟩ :=
    h_P_region_i_epsilon_proposition_existence_and_weighted_c3 n hn Λ hΛ
  refine ⟨1, one_pos, ?_⟩
  intro η hη
  let θ := η / (40 * (n : ℝ))
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < 40 * (n : ℝ) := by positivity
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / (40 * (n : ℝ))) :=
    ⟨div_pos hη.1 hden, div_le_div_of_nonneg_right hη.2 hden.le⟩
  have hLoss : 4 * θ = η / (10 * (n : ℝ)) := by
    dsimp [θ]
    ring
  obtain ⟨C, hC, UC, hUC, eC, heC, hContract⟩ := rr63C_constructedSourceContract hn hΛ hθ
  let UG := Real.exp (-2 * |Real.log (|Λ| / 2)|)
  let U := min U₃ (min UC UG)
  let e := min e₃ (min eC (1/16))
  refine ⟨U, lt_min hU₃ (lt_min hUC (Real.exp_pos _)), e,
    lt_min he₃ (lt_min heC (by norm_num)), (min_le_left _ _).trans heCap, C, hC, ?_⟩
  intro uIn hu _ _ _ _ _ _ _ ε hε c uE cε D S hSB hSE hCS hCSE _ _ df dr g ge dl α loss _ p hp
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1, hu.2⟩
  have huG : -UG ≤ uIn :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1
  have hεC : ε ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hε16 : ε ≤ 1/16 :=
    (hε.2.le.trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : c^2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := b0c_sq_eq n hn
  obtain ⟨hc₀, hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  have hK' : 0 < curveCoeffEps c Λ 0 / 4 := div_pos hK (by norm_num)
  obtain ⟨T, hTB, hTE, _, _, _, hCT, hCTE, hRows⟩ :=
    hContract c hc uIn huC ε hεC
  have hVertex : (uE, uE) ∈ D := hSE ▸ S.coneEps uE ⟨le_rfl, S.hab.le⟩
  have huE := uEps_neg hε.1
  have hE := prescribedRegionI_eq_of_backgroundRestriction hΛ hK hK' huE hVertex.1 S.hab
    S T hSB hTB hSE hTE hCS hCT (hSE.symm ▸ hCSE) hCTE
  have hDS : D ⊆ S.domain :=
    hSB.symm ▸ epsilonRegion_subset_original hΛ hc₀ hc₁ hε.1 hε16 huG
  have hST : S.domain ⊆ T.domain := by
    rw [hSB, hTB]
    intro q hq
    refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans (neg_le_neg ?_)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hK])
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hDT : D ⊆ T.domain := hDS.trans hST
  have hB (q : ℝ × ℝ) (hq : q ∈ D) :
      S.OmegaSq q = T.OmegaSq q ∧ S.radius q = T.radius q ∧ S.phi q = T.phi q :=
    background_fields_eq hΛ hK hK' (hSB ▸ S.solution) (hTB ▸ T.solution)
      (hSB ▸ hCS) (hTB ▸ hCT) (hSB ▸ hDS hq) (hTB ▸ hDT hq)
  have hrB : EqOn S.radius T.radius D := fun q hq => (hB q hq).2.1
  have hrE : EqOn S.radiusEps T.radiusEps D := fun q hq => (hE q hq).2.1
  have hdf : EqOn df (scalarDifference T.phi T.phiEps ε) D := fun q hq => by
    simp only [df, scalarDifference, (hB q hq).2.2, (hE q hq).2.2]
  have hdr : EqOn dr (radiusDifference T.radius T.radiusEps) D := fun q hq => by
    simp only [dr, radiusDifference, hrB hq, hrE hq]
  have hUnique : UniqueDiffOn ℝ D := hSE ▸ S.solutionEps.2.1
  have hBg : g p = Model2.renormLapse T.domain T.OmegaSq T.radius p := by
    have hrS := S.solution.2.2.2.1.differentiableOn (by norm_num) p (hDS hp)
    have hrT := T.solution.2.2.2.1.differentiableOn (by norm_num) p (hDT hp)
    change Model2.renormLapse S.domain S.OmegaSq S.radius p = _
    rw [Model2.renormLapse, Model2.renormLapse, (hB p hp).1,
      ← Model2.partialV_subset hDS hUnique hp hrS,
      ← Model2.partialV_subset hDT hUnique hp hrT, DoubleNull.partialV_congr hrB hp]
  have hGe : ge p = Model2.renormLapse D T.OmegaEpsSq T.radiusEps p := by
    simp only [ge, Model2.renormLapse, (hE p hp).1, DoubleNull.partialV_congr hrE hp]
  have hce : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [hε16]) (sq_pos_iff.mp (by linarith only [hc₀]))
  have htri := rr63Dc2I2_triangleInRegion hce huE hp
  have hEnergy := deltaEnergy_congr_on_triangle hdf htri hp.2.2.1 hp.2.1
  have hLog : dl p = logarithmicGammaDifference
      (Model2.renormLapse T.domain T.OmegaSq T.radius)
      (Model2.renormLapse D T.OmegaEpsSq T.radiusEps) ε p := by
    simp only [dl, logarithmicGammaDifference, hBg, hGe]
  have hBounds := hRows p (hTE.symm ▸ hp)
  rw [hTE, hLoss] at hBounds
  obtain ⟨hEnergyT, hLogT, hRadiusT, _, _⟩ := hBounds
  have hv : p.2 < 0 :=
    hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ hce (hp.2.1.trans_lt huE))
  have hRatio : 1 ≤ |p.1 / p.2| := by
    rw [abs_div, le_div_iff₀ (abs_pos.mpr hv.ne), one_mul,
      abs_of_neg hv, abs_of_neg (hp.2.1.trans_lt huE)]
    exact neg_le_neg hp.2.2.1
  have hPower : |p.1 / p.2|^(c^2+θ) ≤ |p.1 / p.2|^(c^2+loss) := by
    apply Real.rpow_le_rpow_of_exponent_le hRatio
    change c^2 + θ ≤ c^2 + η / (10 * (n : ℝ))
    rw [← hLoss]
    linarith only [hθ.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEnergy, hrB hp]
    simpa only [α, loss, alphaC, mul_div_assoc] using hEnergyT
  · rw [hLog]
    exact hLogT
  · rw [DoubleNull.partialV_congr hdr hp, hrB hp]
    exact hRadiusT.trans (mul_le_mul_of_nonneg_left hPower
      (mul_nonneg (mul_nonneg hC.le hε.1.le) (sq_nonneg _)))

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_region_i_epsilon_proposition_c2_difference_bootstrap_of_skel
