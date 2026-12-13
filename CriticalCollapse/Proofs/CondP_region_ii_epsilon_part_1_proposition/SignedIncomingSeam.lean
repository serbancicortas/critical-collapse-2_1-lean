module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/SignedIncomingSeam.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedFirstStripForcing
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedFirstStripSource
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set B0 B0x287 DoubleNull Elem Geom LocRi191 MeasureTheory NCData O2Chain RrChainC Rrx294

set_option autoImplicit false

/-- Lower M4 of Proposition 6.2 (L.2399, L.2626–2629). On the actual
source first strip, the matched mixed-radius estimate and the signed
Region I integral give the strict incoming seam radius margin. The
positive reserve power allows the incoming cutoff to be chosen before
the fields and the perturbation. The negative-chart radius partner is
then available at every point of the lower incoming slice. -/
theorem mainNoncollapsingProposition_lowerPartners_of_signedForcing
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {θ k B E : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1-(b0c n)^2)
    (hk : 0 < k) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ U > 0, ∀ a ∈ Ico (-U) (0 : ℝ), ∀ V₀ > 0,
    ∀ O₀ r₀ φ₀ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n a V₀) O₀ r₀ φ₀ →
    HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n O₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    (∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r₀ p) →
    ∀ ε ∈ Ioo (0 : ℝ) (min (1/16) (eps1 a)),
    let c := b0c n
    let t := uEps ε
    let m := vCurveEps c Λ ε
    let s := epsilonSeam c Λ ε
    let q := c^2
    let qe := (cEps c ε)^2
    let ne := firstStripIndex c ε
    let D₀ := b0D a
    let D := kM a t s
    let O := paperLapse n O₀
    let r := r₀ ∘ toUV n
    ∀ Oe re φe : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ D Oe re φe →
    HasCenterData D (phiCenterLog (cEps c ε)) Oe re φe →
    (∀ p ∈ D, 0 < partialV D re p) →
    re (t,s) = r (t,s) →
    (∀ u ∈ Icc a t,
      (∫ v in u..m u, (Oe (u,v)*re (u,v)-O (u,v)*r (u,v))) ≤ -k*ε*|u|^2) →
    (∀ p ∈ firstStrip c Λ a ε,
      let γ := Model2.renormLapse D₀ O r p
      let γe := Model2.renormLapse D Oe re p
      let d := chartVPartial (n : ℝ) q D₀ r p
      let de := chartVPartial ne qe D re p
      0 < r p ∧ r p ≤ |p.1| ∧ γ*d ≤ B*|p.1|^q ∧
      |Λ/2*γ*r p*d*(γe/γ*(1+(re p-r p)/r p)*Real.exp (Real.log de-Real.log d)-1)| ≤
        E*ε*|p.1|^(q+1-θ)) →
    re (a,s) < r₀ (a,0) ∧
    ∀ v ∈ Icc a s, ∃ v', (a,v') ∈ b0D a ∧ re (a,v) = r (a,v') := by
  let q := (b0c n)^2
  have hq : q < 1 := (b0Par_c_sq_mem n hn).1.2
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨U₀,hU₀,K,hK,hw⟩ := firstStrip_signedForcing_sourceWidth hn hΛ
  let β := 1-q-θ
  have hβ : 0 < β := sub_pos.mpr hθ₁
  let C := B + 2*E/|Λ|
  have hE' : 0 ≤ 2*E/|Λ| := div_nonneg (by positivity) (abs_nonneg _)
  have hC : 0 ≤ C := add_nonneg hB hE'
  let L := (1+8*(n : ℝ))*C*K^(1-q)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by positivity) hC) (Real.rpow_nonneg hK.le _)
  let L₁ := max 1 L
  have hL₁ : 0 < L₁ := zero_lt_one.trans_le (le_max_left _ _)
  let U₁ := (k/L₁)^β⁻¹
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (div_pos hk hL₁) _
  let U := min U₀ U₁
  refine ⟨U,lt_min hU₀.1 hU₁,?_⟩
  intro a ha V₀ hV₀ O₀ r₀ φ₀ hBg hCentre hSlope ε hε c t m s q' qe ne D₀ D O r
    Oe re φe hPert hCentreE hSlopeE hTrace hRI hStrip
  have hn₁ : 1 ≤ n := by omega
  have hε₁ : ε ≤ 1 := hε.2.le.trans ((min_le_left _ _).trans (by norm_num))
  have ⟨hat,hts,hs,ha₁,hWidth⟩ := hw a
    ⟨(neg_le_neg (min_le_left U₀ U₁)).trans ha.1,ha.2⟩ ε hε
  have ⟨hqe,hne,hScale,hIndex⟩ := firstStrip_signedForcing_sourceIndices hn hε.1.le hε₁
  have haU : |a| ≤ U₁ := by
    rw [abs_of_neg ha.2]
    exact (neg_le.mp ha.1).trans (min_le_right _ _)
  have hEq : L₁*U₁^β = k := by
    dsimp only [U₁]
    rw [← Real.rpow_mul (div_pos hk hL₁).le,inv_mul_cancel₀ hβ.ne',Real.rpow_one]
    field_simp
  have hsmall : L*|a|^β ≤ k := calc
    _ ≤ L₁*U₁^β := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (abs_nonneg _) haU hβ.le)
      (Real.rpow_nonneg (abs_nonneg _) _) hL₁.le
    _ = _ := hEq
  have hSub : D ⊆ D₀ := fun _ hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hs⟩
  have hPaper := B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV₀ hBg
  have hBgPaper : IsDoubleNullSolution 3 Λ D₀ O r (φ₀ ∘ toUV n) := hPaper.1
  have hBgLower := Model2.isDoubleNullSolution_mono hBgPaper hSub hPert.2.1
  have hCentreLower := hasCenterData_restrict (gtContU_solution_two hBgPaper) hCentre hSub hPert.2.1
  have hBgPos (p : ℝ × ℝ) (hp : p ∈ D₀) : 0 < partialV D₀ r p := by
    have hp1 : p.1 < 0 := hp.2.1.trans_lt hp.2.2
    have hu := (b0Vchart_le_iff hn₁ hp1 hp.2.2).2 hp.2.1
    have hq : toUV n p ∈ b0P n a V₀ := ⟨hp.1,hp1,hu,(b0Vchart_neg hp.2.2).le.trans hV₀.le⟩
    have hden : 0 < 2*(n : ℝ)*|b0VGamma n p.2|^(2*(n : ℝ)-1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg hp.2.2).ne) _)
    change 0 < partialV (b0D a) (fun w => r₀ (toUV n w)) p
    rw [hPaper.2 p hp]
    exact div_pos (hSlope _ hq) hden
  let VΓ := b0VGamma n a
  let Vseam := b0Vchart n s
  have hVs : Vseam < 0 := b0Vchart_neg hs
  have hVa : VΓ ≤ Vseam := (b0Vchart_le_iff hn₁ ha.2 hs).2 (hat.trans hts).le
  have hVΓ : VΓ < 0 := b0Vchart_neg ha.2
  have hLine : MapsTo (fun V : ℝ => (a,V)) (Icc VΓ 0) (b0P n a V₀) :=
    fun _ h => ⟨le_rfl,ha.2,h.1,h.2.trans hV₀.le⟩
  have hBackgroundJet (V : ℝ) (hV : V ∈ Icc VΓ 0) :=
    Bnc181.hasDerivWithinAt_slice_v
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hLine hV)) hLine
  have hBgMono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc VΓ 0)
    (fun V hV => (hBackgroundJet V hV).continuousWithinAt)
    (fun V hV => (hBackgroundJet V (interior_subset hV)).mono interior_subset)
    (fun V hV => hSlope _ (hLine (interior_subset hV)))
  have hPosGap : r (a,s) < r₀ (a,0) :=
    hBgMono ⟨hVa,hVs.le⟩ ⟨hVΓ.le,le_rfl⟩ hVs
  have hMargin : re (a,s) < r₀ (a,0) := by
    apply mainNoncollapsingProposition_lowerSeamMargin_of_powerForcing
      hat hts hs hΛ ha₁ hq hqe hnR hne hScale hε.1.le hε₁ hθ hθ₁.le
      hIndex hC hK.le hsmall (gtContU_solution_two hBgLower) (gtContU_solution_two hPert)
      hCentreLower hCentreE hTrace hPosGap hWidth hRI
    intro u hu v hv
    let p : ℝ × ℝ := (u,v)
    have hvneg := hv.2.trans_lt hs
    have hD : p ∈ D := ⟨hu.1,hu.2,(hWidth u hu).1.1.trans hv.1,hv.2⟩
    have hS : p ∈ firstStrip c Λ a ε := ⟨⟨hu.1,hu.2,hv.1,hvneg.le⟩,hv.2⟩
    obtain ⟨hr,hr₁,hSize,hMix⟩ := hStrip p hS
    obtain ⟨h₁,h₂⟩ := firstStrip_signedForcing_of_mixedRadius hΛ hnR hne hvneg
      (abs_pos.mpr (hu.2.trans_lt (uEps_neg hε.1)).ne)
      hr (hBgPaper.2.2.2.2.2.1 p (hSub hD)) (hBgPos p (hSub hD)) (hSlopeE p hD)
      hB hr₁ hSize rfl hMix
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE') (Real.rpow_nonneg (abs_nonneg _) _)),?_⟩
    exact (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hε.1.le) (Real.rpow_nonneg (abs_nonneg _) _)))
  refine ⟨hMargin,?_⟩
  intro v hv
  have hLineE : MapsTo (fun w : ℝ => (a,w)) (Icc a s) D :=
    fun _ h => ⟨le_rfl,hat.le,h⟩
  have hJet (w : ℝ) (hw : w ∈ Icc a s) :=
    Bnc181.hasDerivWithinAt_slice_v
      (hPert.2.2.2.1.differentiableOn (by norm_num) _ (hLineE hw)) hLineE
  have hMono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a s)
    (fun w hw => (hJet w hw).continuousWithinAt)
    (fun w hw => (hJet w (interior_subset hw)).mono interior_subset)
    (fun w hw => hSlopeE _ (hLineE (interior_subset hw)))
  have hUpper := (hMono.monotoneOn hv ⟨(hat.trans hts).le,le_rfl⟩ hv.2).trans_lt hMargin
  have hZero : r₀ (a,VΓ) = 0 := (hCentre.1 (a,a) ⟨le_rfl,le_rfl,ha.2⟩).2.mpr rfl
  have hNonneg := (hCentreE.1 (a,v) (hLineE hv)).1
  have hCont : ContinuousOn (fun V => r₀ (a,V)) (Icc VΓ 0) :=
    hBg.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hLine
  obtain ⟨V,hV,heq⟩ := intermediate_value_Icc hVΓ.le hCont
    (show re (a,v) ∈ Icc (r₀ (a,VΓ)) (r₀ (a,0)) from ⟨hZero.symm ▸ hNonneg,hUpper.le⟩)
  have hVneg : V < 0 := hV.2.lt_of_ne (fun h => hUpper.ne (h ▸ heq.symm))
  have hv' := b0vOfV_neg (n := n) hVneg
  have hMap := b0Vchart_b0vOfV hn₁ hVneg
  refine ⟨b0vOfV n V,⟨le_rfl,?_,hv'⟩,?_⟩
  · apply (b0Vchart_le_iff hn₁ ha.2 hv').mp
    rw [hMap]
    exact hV.1
  · change re (a,v) = r₀ (a,b0Vchart n (b0vOfV n V))
    rw [hMap]
    exact heq.symm

end CriticalCollapse.Cond.FirstStripMargin
