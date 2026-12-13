module

public import CriticalCollapse.Proofs.Skel.BN_DEF
import CriticalCollapse.Proofs.BnChainB.RadialInterval
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.BnChainE.ExtensionGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainB BnChainC Bnc181 Cext206 DoubleNull Elem
open scoped ContDiff

set_option autoImplicit false

private theorem c21On_of_contDiffOn_three {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : IsCompact D) (hconv : Convex ℝ D) (hDiff : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) : C21On D f := by
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (m := 3) (by norm_num) hDiff)
  refine ⟨hf.of_le (by norm_num), ⟨Real.toNNReal C, ?_⟩⟩
  apply hconv.lipschitzOnWith_of_nnnorm_fderivWithin_le
    (hf.differentiableOn_iteratedFDerivWithin (by norm_num) hDiff)
  intro p hp
  change ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 2 f D) D p‖ ≤ (Real.toNNReal C : ℝ)
  rw [norm_fderivWithin_iteratedFDerivWithin]
  exact (hC p hp).trans (Real.le_coe_toNNReal C)

/-- The retained backward solution is in the comparison class of BN-17. -/
private theorem member_classK {Λ uIn t X : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain uIn t X) Ω r φ) :
    MemClassK Λ (bnc04Domain uIn t X) Ω r φ := by
  obtain ⟨_, hDiff, hΩ, hr, hφ, hpos, heqs⟩ := hs
  have toC21 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (bnc04Domain uIn t X)) :
      C21On (bnc04Domain uIn t X) f :=
    c21On_of_contDiffOn_three (BnChainE.bndExt_compact_polygon uIn t X)
      (bn17_convex uIn t X) hDiff hf
  exact ⟨toC21 hΩ, toC21 (hr.of_le (by norm_num)), toC21 hφ, hpos,
    fun p hp => Model2.doubleNullSystemAt_iff.mpr (heqs p hp)⟩

set_option linter.unusedVariables false in
/-- BN-DEF. The audited conclusion uses the D6 inverse and perturbed radial
margin supplied for each retained member by the audited premises. -/
theorem BN_DEF_of_skel (h_BN_10 : Skel.BN_10) : Skel.BN_DEF := by
  unfold Skel.BN_DEF
  intro n hn Λ hΛ c q κ hc U_F εF η hη CE hCE CI Cd Cc εMG hCI hCd hCc hMG
    U hU V₀ hV₀ V₆ hV₆ κ₁ VSharp VFlat uIn huIn Ωbg rbg φbg hBg
    rIn I μ ε₂ ε₃ εStar hStar extra hExtra K Ω r φ T cut X D R J ρRange ξ d φ₀ a
    hMixed hRadial
  have huAbs : 0 < |uIn| := abs_pos.mpr huIn.2.ne
  have huAbsSmall : |uIn| < 1 := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1, hU.2]
  have hExtLine : MapsTo (fun V : ℝ => (uIn, V)) (Icc 0 V₀) (regionExt uIn V₀) :=
    fun _ hV => ⟨le_rfl, huIn.2, hV⟩
  have hExt : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  let slope := (κ / 4) * |uIn| ^ (q + 2)
  have hSlope : 0 < slope := (hBg.2.2.1 _ (hExtLine (left_mem_Icc.mpr hV₀.le))).2
  have hκ : 0 < κ := by
    have h := (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos huAbs (q + 2))).mp hSlope
    linarith
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by
    dsimp only [κ₁]
    positivity
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hSharpLe : VSharp ≤ V₀ := (min_le_right _ _).trans hV₆.2
  have hFlat : 0 < VFlat := half_pos hSharp
  have hFlatSharp : VFlat < VSharp := half_lt_self hSharp
  have hFlatLe : VFlat ≤ V₀ := hFlatSharp.le.trans hSharpLe
  have hFlatMem : VFlat ∈ Icc 0 V₀ := ⟨hFlat.le, hFlatLe⟩
  have hRadiusReg := hBg.1.1.2.2.2.1.mono hExt
  have hTraceBg : ContDiffOn ℝ 1 (fun V => rbg (uIn, V)) (Icc 0 V₀) :=
    (hRadiusReg.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hExtLine
  have hSlopeBound (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      slope ≤ derivWithin (fun W => rbg (uIn, W)) (Icc 0 V₀) V := by
    rw [(GammaCe.trace_hasDerivWithinAt hExtLine
      (hRadiusReg.differentiableOn (by norm_num) _ (hExtLine hV))).derivWithin
        (uniqueDiffOn_Icc hV₀ V hV)]
    exact (hBg.2.2.1 _ (hExtLine hV)).1
  have hGap₀ : slope * VFlat ≤ rIn - rbg (uIn, 0) := by
    simpa only [sub_zero, rIn] using bn10_background_gap hV₀ hTraceBg hSlopeBound
      (left_mem_Icc.mpr hV₀.le) hFlatMem hFlat.le
  have hrIn : 0 < rIn := by
    have h := hBg.2.2.2.1.2 _ (hExtLine hFlatMem)
    exact h.2.2.trans_le (h.2.1.trans h.1)
  have hμEq : 2 * μ = slope * (VSharp - VFlat) := by
    dsimp only [μ, slope]
    ring
  have hμ : 0 < μ := by
    have h := mul_pos hSlope (sub_pos.mpr hFlatSharp)
    linarith only [h, hμEq]
  have hGap : rIn + 2 * μ ≤ rbg (uIn, V₀) := by
    have hEnd := bn10_background_gap hV₀ hTraceBg hSlopeBound hFlatMem
      (right_mem_Icc.mpr hV₀.le) hFlatLe
    have hWidth := mul_le_mul_of_nonneg_left (sub_le_sub_right hSharpLe VFlat) hSlope.le
    change slope * (V₀ - VFlat) ≤ rbg (uIn, V₀) - rIn at hEnd
    linarith only [hEnd, hWidth, hμEq]

  have hFuture := R1fu287.r1fU Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
  have hUF : 0 < U_F := hFuture.2.2.2.2.1
  have hUFsmall : U_F < 1 := by
    have hEq : U_F = (4 / 5 : ℝ) *
        R1fu287.r1fU_U3 Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2 := hFuture.2.2.2.2.2.1
    rw [hEq]
    linarith only [hFuture.2.1]
  obtain ⟨hε₁, hεF, hTime⟩ := bnDef_logarithmic_cutoffs huIn.2 huAbsSmall hUF hUFsmall
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₃ : 0 < ε₃ := by dsimp only [ε₃]; positivity
  let εFam := familyThreshold (eps1 uIn) ε₂ ε₃ εStar εMG εF extra
  obtain ⟨hFam, hHalf, hFam₁, hFam₂, hFam₃, hFamStar, hFamMG, hFamF, hFamExtra⟩ :=
    bnDef_threshold hε₁ hε₂ hε₃ hStar hMG hεF hExtra
  let trace := fun ε v => φ ε (uIn, v)
  let family := negativeFamily trace ξ φ₀
  have hMember (lam : ℝ) (hlam : lam < 0) : family lam = d (-lam) :=
    (bnDef_members trace ξ φ₀).2 lam hlam
  have hMixedRange {ε : ℝ} (he : ε ∈ Ioo 0 εFam) :
      ε ∈ Ioo 0 (min (eps1 uIn) εStar) :=
    ⟨he.1, lt_min (he.2.trans_le hFam₁) (he.2.trans_le hFamStar)⟩
  have hRadialRange {ε : ℝ} (he : ε ∈ Ioo 0 εFam) :
      ε ∈ Ioo 0 (min (min (eps1 uIn) ε₂) εStar) :=
    ⟨he.1, lt_min (lt_min (he.2.trans_le hFam₁) (he.2.trans_le hFam₂))
      (he.2.trans_le hFamStar)⟩
  have hTimes {ε : ℝ} (he : ε ∈ Ioo 0 εFam) :=
    hTime ε he.1 (lt_min (he.2.trans_le hFam₁) (he.2.trans_le hFamF))
  have hLine {ε : ℝ} (he : ε ∈ Ioo 0 εFam) : MapsTo (fun v => (uIn, v)) (J ε) (D ε) :=
    fun _ hv => ⟨le_rfl, (hTimes he).1.le, hv⟩
  have hRange {ε : ℝ} (he : ε ∈ Ioo 0 εFam) : I ⊆ ρRange ε :=
    Icc_subset_Icc_right (le_trans (le_add_of_nonneg_right hμ.le)
      (hRadial ε (hRadialRange he)).1)
  have hBgReg : ContDiffOn ℝ 3 φ₀ I := by
    simpa only [gaugeF, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (hBg.2.2.2.2.1 VFlat ⟨hFlat, hFlatLe⟩).2.1
  have hRegular : ∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I := by
    refine bn14_negative_members (I := J) hBgReg ?_ ?_ ?_
    · intro ε he
      exact (hMixed ε (hMixedRange he)).2.2.2.1.2.2.2.2.1.comp
        (contDiffOn_const.prodMk contDiffOn_id) (hLine he)
    · intro ε he
      exact (hRadial ε (hRadialRange he)).2.1.mono (hRange he)
    · intro ε he
      exact (hRadial ε (hRadialRange he)).2.2.2.1
  refine ⟨εFam, hFam, family, rfl, hHalf, hFam₁, hFam₂, hFam₃, hFamStar, hFamMG, hFamF,
    hFamExtra, hrIn, hμ, hGap, (bnDef_members trace ξ φ₀).1,
    fun lam hlam => hMember lam hlam.2, hRegular, ?_⟩
  intro ε he t
  obtain ⟨ht, htNeg, htF⟩ := hTimes he
  obtain ⟨_, htX, _, hSol, hPos, hCentre, _, hAtZero⟩ := hMixed ε (hMixedRange he)
  obtain ⟨hMargin, _, hInv, hMaps, hDatum⟩ := hRadial ε (hRadialRange he)
  have hW₀ : 2 * r ε (uIn, K ε 0) < 2 * rIn := by
    have hε : ε ≤ ε₃ := he.2.le.trans hFam₃
    have hProduct : Cc * ε ≤ κ * VFlat * |uIn| ^ η / 8 := by
      change ε ≤ κ * VFlat * |uIn| ^ η / (8 * Cc) at hε
      have h := (le_div_iff₀ (by positivity : 0 < 8 * Cc)).mp hε
      nlinarith only [h]
    have hPower : |uIn| ^ η * |uIn| ^ (q + 2 - η) = |uIn| ^ (q + 2) := by
      rw [← Real.rpow_add huAbs]
      congr 1
      ring
    have hHalfGap : Cc * ε * |uIn| ^ (q + 2 - η) ≤ slope * VFlat / 2 := by
      calc
        _ ≤ (κ * VFlat * |uIn| ^ η / 8) * |uIn| ^ (q + 2 - η) :=
          mul_le_mul_of_nonneg_right hProduct (Real.rpow_pos_of_pos huAbs _).le
        _ = slope * VFlat / 2 := by
          rw [div_mul_eq_mul_div, mul_assoc, hPower]
          dsimp only [slope]
          ring
    linarith only [hAtZero, hHalfGap, hGap₀, mul_pos hSlope hFlat]
  have hRight (ρ : ℝ) (hρ : ρ ∈ I) : R ε (ξ ε ρ) = ρ := hInv.2 (hRange he hρ)
  have hAtNeg : family (-ε) = d ε := by
    simpa only [neg_neg] using hMember (-ε) (neg_neg_of_pos he.1)
  refine ⟨ht, htNeg, htF.le, hW₀, hMargin, hMaps, hRight, ?_, ?_⟩
  · simpa only [hAtNeg] using hDatum
  intro Ω' r' φ' hClass' hPos' hCentre' hTop
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (a ε) (Icc uIn t) := by
    apply contDiffOn_const.mul
    exact Real.contDiffOn_log.comp contDiffOn_id.neg
      (fun u hu => neg_ne_zero.mpr (hu.2.trans_lt htNeg).ne)
  obtain ⟨_, hRadius, hScalar⟩ := Cext206.bn17 hΛ le_rfl ht htNeg htX ha
    (member_classK hSol) hClass' hPos hPos' hCentre hCentre' hTop
  rw [hAtNeg]
  intro ρ hρ
  let R' := fun v => r' (uIn, v)
  let ξ' := invFunOn R' (J ε)
  have hWitness : ∃ v ∈ J ε, R' v = ρ :=
    ⟨ξ ε ρ, hMaps hρ, (hRadius (hLine he (hMaps hρ))).symm.trans (hRight ρ hρ)⟩
  have hξ'Mem : ξ' ρ ∈ J ε := invFunOn_mem hWitness
  have hξ'Eval : R ε (ξ' ρ) = ρ :=
    (hRadius (hLine he hξ'Mem)).trans (invFunOn_eq hWitness)
  have hSame : ξ ε ρ = ξ' ρ :=
    (congrArg (ξ ε) hξ'Eval.symm).trans (hInv.1 hξ'Mem)
  change φ ε (uIn, ξ ε ρ) = φ' (uIn, ξ' ρ)
  rw [hSame]
  exact hScalar (hLine he hξ'Mem)

end CriticalCollapse.Cond
