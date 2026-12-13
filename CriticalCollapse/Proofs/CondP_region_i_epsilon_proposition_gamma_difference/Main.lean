module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_gamma_difference
public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.RiEps.PrescribedBackgroundRestriction

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem GammaCe NCData Ri211 RiEps RrChainA Rrx294
open scoped Function

set_option autoImplicit false

/-- At small negative incoming times, the epsilon region lies in the
original background strip. The logarithmic change of the curve coefficient
and the change of the power of `|u|` have a common factor `c² - cε²`. -/
private theorem epsilonRegion_subset_original {c Λ ε uIn : ℝ}
    (hΛ : Λ < 0) (hc₀ : (7/8 : ℝ) ≤ c^2) (hc₁ : c^2 < 1)
    (he : 0 < ε) (he₁ : ε ≤ 1/16)
    (huIn : -Real.exp (-2 * |Real.log (|Λ| / 2)|) ≤ uIn) :
    regionIEps uIn (uEps ε) c Λ ε ⊆ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  intro p hp
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hu₀ := abs_pos.mpr hu.ne
  have hsmall : |p.1| ≤ Real.exp (-2 * |Real.log (|Λ| / 2)|) := by
    rw [abs_of_neg hu]
    linarith only [huIn, hp.1]
  have hlu := (Real.log_le_log hu₀ hsmall).trans_eq (Real.log_exp _)
  obtain ⟨_, _, _, hd₀, hd₁, _⟩ := rrP_parameterShifts hc₀ hc₁ he.le he₁
  have hc : 0 < c^2 := by linarith only [hc₀]
  have hd : 0 < (cEps c ε)^2 := by linarith only [hd₀]
  have hproduct : (1/2 : ℝ) ≤ c^2 * (cEps c ε)^2 := by
    calc
      _ ≤ (7/8 : ℝ) * (3/4) := by norm_num
      _ ≤ _ := mul_le_mul hc₀ hd₀.le (by norm_num) hc.le
  let L := Real.log (|Λ| / 2)
  have hratio : -2 * |L| ≤ L / (c^2 * (cEps c ε)^2) := by
    apply (le_div_iff₀ (mul_pos hc hd)).2
    nlinarith only [mul_nonneg (abs_nonneg L) (sub_nonneg.mpr hproduct), neg_abs_le L]
  have hlog (t : ℝ) :
      Real.log (curveCoeffEps c Λ t) =
        -2 * Real.log 4 + L / (cEps c t)^2 := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    unfold curveCoeffEps zEps
    simp only [Real.rpow_eq_pow]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
      (Real.rpow_pos_of_pos hL _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow hL]
    dsimp only [L]
    rw [Real.log_div hL.ne' (by norm_num), h4]
    generalize (cEps c t)^2 = a
    by_cases ht : a = 0
    · simp [ht]
    · field_simp
      ring
  have hcoef : curveCoeffEps c Λ 0 * |p.1|^(c^2+2) ≤
      curveCoeffEps c Λ ε * |p.1|^((cEps c ε)^2+2) := by
    apply (Real.log_le_log_iff
      (mul_pos (rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos hu₀ _))
      (mul_pos (rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos hu₀ _))).mp
    rw [Real.log_mul (rrP_curveCoefficient_pos hΛ).ne' (Real.rpow_pos_of_pos hu₀ _).ne',
      Real.log_mul (rrP_curveCoefficient_pos hΛ).ne' (Real.rpow_pos_of_pos hu₀ _).ne',
      Real.log_rpow hu₀, Real.log_rpow hu₀, hlog, hlog]
    rw [show cEps c 0 = c by simp [cEps]]
    have hquot (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
        L / y - L / x = (x-y) * (L / (x*y)) := by
      field_simp
    have H := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr (hlu.trans hratio))
    nlinarith only [H, hquot _ _ hc.ne' hd.ne']
  have hv := hp.2.2.2
  rw [rrP_curveFormula (sq_pos_iff.mp hd)] at hv
  exact ⟨hp.1, hu, hp.2.2.1, hv.trans (neg_le_neg hcoef)⟩

/-- Transfer the background gamma from the enlarged strip to the original one. -/
private theorem backgroundGamma_eq {c Λ uIn K K' : ℝ} (hΛ : Λ < 0)
    (hK : 0 < K) (hK' : 0 < K')
    {O r φ O' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (regionK (c^2) K uIn) O r φ)
    (ht : IsDoubleNullSolution 3 Λ (regionK (c^2) K' uIn) O' r' φ')
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r φ)
    (hd' : HasCenterData (regionK (c^2) K' uIn) (phiCenterLog c) O' r' φ')
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) (hp' : p ∈ regionK (c^2) K' uIn) :
    Model2.renormLapse (regionK (c^2) K uIn) O r p =
      Model2.renormLapse (regionK (c^2) K' uIn) O' r' p := by
  rcases hp.2.2.1.lt_or_eq with hOff | hAxis
  · obtain ⟨hFields, hRadius⟩ :=
      backgroundRegionI_jets_eq_on_overlap hΛ hK hK' hs ht hd hd' p hp hp' hOff
    have hO : O p = O' p := by
      simpa using congrArg (fun F => F 0) (hFields 0 (by decide)).1
    have hr : partialV (regionK (c^2) K uIn) r p =
        partialV (regionK (c^2) K' uIn) r' p := by
      have h := congrArg (fun F => F (fun _ => (0, 1))) (hRadius 1 (by decide))
      simpa only [iteratedFDerivWithin_one_apply (hs.2.1 p hp),
        iteratedFDerivWithin_one_apply (ht.2.1 p hp'), partialV] using h
    simp only [Model2.renormLapse, hO, hr]
  · have h := hd.2 p hp hAxis
    have h' := hd'.2 p hp' hAxis
    simp only [Model2.renormLapse, h.1, h'.1, h.2.2.2.2.1, h'.2.2.2.2.1]

private theorem iterate_partialV_eq {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (i : ℕ) : EqOn ((partialV D)^[i] f) ((partialV D)^[i] g) D := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fun p hp => DoubleNull.partialV_congr ih hp

/-- Proposition 6.3, outgoing gamma differences of orders zero through two. -/
theorem P_region_i_epsilon_proposition_gamma_difference_of_skel
    (h_P_region_i_epsilon_proposition_c2_difference_bootstrap :
      Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap) :
    Skel.P_region_i_epsilon_proposition_gamma_difference := by
  intro n hn Λ hΛ
  obtain ⟨η₀, hη₀, hBootstrap⟩ :=
    h_P_region_i_epsilon_proposition_c2_difference_bootstrap n hn Λ hΛ
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, ?_⟩
  intro η hη
  obtain ⟨UB, hUB, eB, heB, heCap, _⟩ :=
    hBootstrap η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨UG, hUG, eG, heG, C, hC, hGamma⟩ :=
    FrontierRR.rr63D_constructedSourceContract hn hΛ
      ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  let U₀ := Real.exp (-2 * |Real.log (|Λ| / 2)|)
  let U := min UB (min UG U₀)
  let e := min eB (min eG (1/16))
  refine ⟨U, lt_min hUB (lt_min hUG (Real.exp_pos _)), e,
    lt_min heB (lt_min heG (by norm_num)), (min_le_left _ _).trans heCap, C, hC, ?_⟩
  intro uIn hu _ _ _ _ _ _ _ ε hε c uE cε D S hSB hSE hCS hCSE _ _
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  obtain ⟨hc₀, hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hUG' : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hU₀' : U ≤ U₀ := (min_le_right _ _).trans (min_le_right _ _)
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg hUG').trans hu.1, hu.2⟩
  have hu₀ : -U₀ ≤ uIn := (neg_le_neg hU₀').trans hu.1
  have heG' : e ≤ eG := (min_le_right _ _).trans (min_le_left _ _)
  have he16 : ε ≤ 1/16 :=
    (hε.2.le.trans (min_le_left _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεG : ε ∈ Ioo 0 (min eG (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ heG')⟩
  have hVertex : (uE, uE) ∈ D := hSE ▸ S.coneEps uE ⟨le_rfl, S.hab.le⟩
  have hIn : uIn ≤ uE := hVertex.1
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  obtain ⟨T, hTB, hTE, _, _, _, hCT, hCTE, _, _, _, hRows⟩ :=
    hGamma c hc uIn huG ε hεG
  have hFields := prescribedRegionI_eq_of_backgroundRestriction hΛ hK (div_pos hK (by norm_num))
    (uEps_neg hε.1) hIn S.hab S T hSB hTB hSE hTE hCS hCT (hSE.symm ▸ hCSE) hCTE
  have hSubS : D ⊆ S.domain := hSB.symm ▸ epsilonRegion_subset_original hΛ hc₀ hc₁ hε.1 he16 hu₀
  have hSubT : S.domain ⊆ T.domain := by
    rw [hSB, hTB]
    intro p hp
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans (neg_le_neg ?_)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hK])
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hBg : EqOn (Model2.renormLapse S.domain S.OmegaSq S.radius)
      (Model2.renormLapse T.domain T.OmegaSq T.radius) D := by
    intro p hp
    have H := backgroundGamma_eq hΛ hK (div_pos hK (by norm_num))
      (hSB ▸ S.solution) (hTB ▸ T.solution) (hSB ▸ hCS) (hTB ▸ hCT)
      (hSB ▸ hSubS hp) (hTB ▸ hSubT (hSubS hp))
    simpa only [← hSB, ← hTB] using H
  have hRad : EqOn S.radiusEps T.radiusEps D := fun p hp => (hFields p hp).2.1
  have hPert : EqOn (Model2.renormLapse D S.OmegaEpsSq S.radiusEps)
      (Model2.renormLapse D T.OmegaEpsSq T.radiusEps) D := by
    intro p hp
    simp only [Model2.renormLapse, (hFields p hp).1, DoubleNull.partialV_congr hRad hp]
  let F := fun q => Model2.renormLapse D S.OmegaEpsSq S.radiusEps q -
    Model2.renormLapse S.domain S.OmegaSq S.radius q
  have hBgWithin : EqOn (Model2.renormLapse T.domain T.OmegaSq T.radius)
      (Model2.renormLapse D T.OmegaSq T.radius) D := by
    intro p hp
    have hSub : D ⊆ T.domain := fun _ hq => hSubT (hSubS hq)
    have hUnique : UniqueDiffOn ℝ D := hSE ▸ S.solutionEps.2.1
    rw [Model2.renormLapse, Model2.renormLapse, Model2.partialV_subset hSub hUnique hp
      (T.solution.2.2.2.1.differentiableOn (by norm_num) p (hSub hp))]
  let G := fun q => Model2.renormLapse D T.OmegaEpsSq T.radiusEps q -
    Model2.renormLapse D T.OmegaSq T.radius q
  have hEq : EqOn F G D := fun p hp => congrArg₂ (· - ·) (hPert hp) ((hBg hp).trans (hBgWithin hp))
  have hLoss : 4 * (η / (40 * (n : ℝ))) = η / (10 * (n : ℝ)) := by ring
  intro γ γε loss p hp i hi
  change |((partialV D)^[i] F) p| ≤ C * ε * |p.2|^(-(i : ℝ)) * |p.1 / p.2|^(c^2+loss)
  rw [iterate_partialV_eq hEq i hp]
  have hRowsP := hRows p (hTE.symm ▸ hp)
  have hBounds :
      |G p| ≤ C*ε*|p.1/p.2|^(c^2+loss) ∧
      |partialV D G p| ≤ C*ε*|p.2|⁻¹*|p.1/p.2|^(c^2+loss) ∧
      |partialV D (partialV D G) p| ≤ C*ε/|p.2|^2*|p.1/p.2|^(c^2+loss) := by
    dsimp only at hRowsP
    rw [hTE, hLoss] at hRowsP
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h0, h1, h2⟩ :=
      hRowsP
    exact ⟨h0, h1, h2⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl
  · simpa using hBounds.1
  · simpa only [Function.iterate_one, Nat.cast_one, Real.rpow_neg_one] using hBounds.2.1
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_ofNat,
      Real.rpow_neg (abs_nonneg _), Real.rpow_two, div_eq_mul_inv] using hBounds.2.2

end CriticalCollapse.Cond
