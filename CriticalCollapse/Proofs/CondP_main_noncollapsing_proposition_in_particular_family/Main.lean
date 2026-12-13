module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_13
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_convergence_on_c_in
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_existence_single_solution
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_in_particular_family

import CriticalCollapse.Proofs.CondBN_THM.Forward
import CriticalCollapse.Proofs.CondBN_THM.Gluing
import CriticalCollapse.Proofs.NonColl.PrescribedMatchingCone
import CriticalCollapse.Proofs.NonColl.RetainedBackwardPiece
import CriticalCollapse.Proofs.NonColl.BackwardRadiusParametrization

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 BnChainA BnChainB BnChainC CextO Elem FrontierBP Geom NonColl
open scoped BigOperators

set_option autoImplicit false

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in (TeX L.2399). Restrict the matched BN-05e regional estimates to the common interval
and sum the three derivative orders at the coefficient fixed in the source. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_atStandingConstant
    {x₁ x₂ x₃ rEnd rBg rIn C₀ ε : ℝ} {d f : ℝ → ℝ}
    (h₁ : 0 < x₁) (h₂ : x₁ < x₂) (h₃ : x₂ < x₃) (h₄ : x₃ < rEnd)
    (hrIn : 0 < rIn) (hMargin : rIn < rEnd) (hSub : rEnd ≤ rBg)
    (hd : ContDiffOn ℝ 3 d (Icc 0 rEnd)) (hf : ContDiffOn ℝ 2 f (Icc 0 rBg))
    (hPieces :
      let estimate := fun S : Set ℝ =>
        S ⊆ Icc 0 rBg ∧ ∀ ρ ∈ S, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i d S ρ - iteratedDerivWithin i f (Icc 0 rBg) ρ| ≤
            (C₀ / 3) * ε
      estimate (Icc 0 x₁) ∧ estimate (Icc x₁ x₂) ∧
      estimate (Icc x₂ x₃) ∧ estimate (Icc x₃ rEnd)) :
    ∀ ρ ∈ Icc 0 rIn, (∑ i ∈ Finset.range 3,
      |iteratedDerivWithin i d (Icc 0 rIn) ρ - iteratedDerivWithin i f (Icc 0 rIn) ρ|) ≤
        C₀ * ε := by
  intro ρ hρ
  have hR : 0 < rEnd := hrIn.trans hMargin
  have hB : 0 < rBg := hR.trans_le hSub
  have hRestrict {g : ℝ → ℝ} {a b R : ℝ} {i : ℕ}
      (hab : a < b) (hR : 0 < R) (hg : ContDiffOn ℝ 2 g (Icc 0 R))
      (hS : Icc a b ⊆ Icc 0 R) (hρ : ρ ∈ Icc a b) (hi : i ≤ 2) :
      iteratedDerivWithin i g (Icc a b) ρ = iteratedDerivWithin i g (Icc 0 R) ρ := by
    have hi' : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hi
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hS (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hR)
      (hg.of_le hi') hρ]
  have hWhole (i : ℕ) (hi : i ≤ 2) :
      |iteratedDerivWithin i d (Icc 0 rEnd) ρ -
        iteratedDerivWithin i f (Icc 0 rBg) ρ| ≤ (C₀ / 3) * ε := by
    have hTransfer {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ rEnd) (hab : a < b)
        (hm : ρ ∈ Icc a b)
        (hBound : |iteratedDerivWithin i d (Icc a b) ρ -
          iteratedDerivWithin i f (Icc 0 rBg) ρ| ≤ (C₀ / 3) * ε) :
        |iteratedDerivWithin i d (Icc 0 rEnd) ρ -
          iteratedDerivWithin i f (Icc 0 rBg) ρ| ≤ (C₀ / 3) * ε := by
      simpa only [hRestrict hab hR (hd.of_le (by decide)) (Icc_subset_Icc ha hb) hm hi]
        using hBound
    obtain ⟨hI, hS₁, hS₂, hE⟩ := hPieces
    rcases le_total ρ x₁ with h | h
    · exact hTransfer le_rfl (h₂.trans (h₃.trans h₄)).le h₁ ⟨hρ.1, h⟩
        (hI.2 ρ ⟨hρ.1, h⟩ i hi)
    rcases le_total ρ x₂ with h' | h'
    · exact hTransfer h₁.le (h₃.trans h₄).le h₂ ⟨h, h'⟩ (hS₁.2 ρ ⟨h, h'⟩ i hi)
    rcases le_total ρ x₃ with h'' | h''
    · exact hTransfer (h₁.trans h₂).le h₄.le h₃ ⟨h', h''⟩ (hS₂.2 ρ ⟨h', h''⟩ i hi)
    · exact hTransfer (h₁.trans (h₂.trans h₃)).le le_rfl h₄ ⟨h'', hρ.2.trans hMargin.le⟩
        (hE.2 ρ ⟨h'', hρ.2.trans hMargin.le⟩ i hi)
  calc
    _ ≤ ∑ _i ∈ Finset.range 3, (C₀ / 3) * ε := by
      apply Finset.sum_le_sum
      intro i hi
      have hi₂ : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [hRestrict hrIn hR (hd.of_le (by decide)) (Icc_subset_Icc le_rfl hMargin.le) hρ hi₂,
        hRestrict hrIn hB hf (Icc_subset_Icc le_rfl (hMargin.le.trans hSub)) hρ hi₂]
      exact hWhole i hi₂
    _ = C₀ * ε := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num; ring

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(Proposition 6.2, TeX L.2398–2402). The matched BN-05e comparison supplies
the radius error used by BN-10. BN-12 gluing and BN-13 maximality use
the datum induced by that same member on the common radial interval.
The target supplies the selected developments and the regional bounds at
the standing coefficient, so those two premises suffice for the existence
and convergence steps of this assembly. -/
theorem P_main_noncollapsing_proposition_in_particular_family_of_skel
    (h_BN_05e : Skel.BN_05e) (h_BN_10 : Skel.BN_10)
    (h_BN_13 : Skel.BN_13)
    (h_P_main_noncollapsing_proposition_convergence_on_c_in :
      Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (h_P_main_noncollapsing_proposition_existence_single_solution :
      Skel.P_main_noncollapsing_proposition_existence_single_solution) :
    Skel.P_main_noncollapsing_proposition_in_particular_family := by
  clear h_P_main_noncollapsing_proposition_convergence_on_c_in
    h_P_main_noncollapsing_proposition_existence_single_solution
  intro n hn Λ hΛ convergenceConstant hConstant c κ η hη CE hCE
  obtain ⟨U, hU, hUone, hBN10⟩ := h_BN_10 n hn Λ hΛ CE hCE
  refine ⟨U, ⟨hU, hUone⟩, ?_⟩
  intro uIn hu C₀ V₀ hV₀ V₆ hV₆ CI Ωbg rbg φbg hBg κ₁ VSharp rIn I J f T
    εSelected hεSelected K Ω r φ cut VCut X R d F ρI ρS ρE hSelected hGeometry
    hRegional hRadius
  let Jε := fun ε => Icc 0 (R ε (X ε))
  have huOne : uIn ∈ Ioo (-1 : ℝ) 0 := ⟨(neg_lt_neg hUone).trans_le hu.1, hu.2⟩
  have hAbs : |uIn| ∈ Ioo (0 : ℝ) 1 := by
    rw [abs_of_neg hu.2]
    exact ⟨neg_pos.mpr hu.2, neg_lt.mpr huOne.1⟩
  have hC₀ : 0 < C₀ := hConstant _ hAbs
  have hκ : 0 < κ := by
    have h := (hBg.2.2.1 (uIn, 0) ⟨le_rfl, hu.2, le_rfl, hV₀.le⟩).2
    linarith only [pos_of_mul_pos_left h (by positivity)]
  have hCEpos := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  have hVSharp : VSharp ∈ Ioo 0 V₀ := by
    refine ⟨lt_min (by positivity) hV₆.1, (min_le_left _ _).trans_lt ?_⟩
    have h := (bn10_canonical_width (n := n) hκ hCEpos hV₀).2.2
    exact h.2 ▸ h.1
  have hε₁ : 0 < eps1 uIn := by
    apply one_div_pos.mpr
    exact Real.logb_pos (by norm_num)
      ((lt_div_iff₀ hAbs.1).mpr (by simpa using hAbs.2))
  let εStar := min (min 1 (eps1 uIn)) εSelected
  have hεStar : 0 < εStar := lt_min (lt_min one_pos hε₁) hεSelected
  have starSelected {ε : ℝ} (hε : ε ∈ Ioo 0 εStar) : ε ∈ Ioo 0 εSelected :=
    ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  let Dext := regionExt uIn V₀
  have hExterior := hBg.2.2.2.2.2.2.2.2
  have hLower (p : ℝ × ℝ) (hp : p ∈ Dext) :
      κ / 4 * |p.1|^(c^2 + 2) ≤ partialV Dext rbg p ∧ Ωbg p ≤ CE * |p.1|^c^2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLapseUpper, _⟩ := hExterior p hp
    exact ⟨(hBg.2.2.1 p hp).1, hLapseUpper⟩
  have hUpper (p : ℝ × ℝ) (hp : p ∈ Dext) :
      CE⁻¹ * |p.1|^c^2 ≤ Ωbg p ∧ partialV Dext rbg p ≤ CE * |p.1|^(c^2 + 2) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hRadiusDeriv, _, _, hLapseLower, _⟩ := hExterior p hp
    have h := hRadiusDeriv 1 (by norm_num)
    simp only [Function.iterate_one, Nat.cast_one, one_mul] at h
    refine ⟨?_, ?_⟩
    · exact hLapseLower
    · simpa only [c, show b0c n ^ 2 + 1 + 1 = b0c n ^ 2 + 2 by ring] using
        (le_abs_self _).trans h
  have hrZero : 0 < rbg (uIn, 0) :=
    let h := hBg.2.2.2.1.2 (uIn, 0) ⟨le_rfl, hu.2, le_rfl, hV₀.le⟩
    h.2.2.trans_le h.2.1
  have hRetained (ε : ℝ) (hε : ε ∈ Ioo 0 εSelected) :
      let t := uEps ε
      let Dε := kM uIn t (X ε)
      (uIn < t ∧ uIn < X ε ∧ IsDoubleNullSolution 3 Λ Dε (Ω ε) (r ε) (φ ε) ∧
        r ε (uIn, uIn) = 0 ∧
        ∀ ξ ∈ Icc uIn (X ε), 0 < partialV Dε (r ε) (uIn, ξ)) ∧
      ContDiffOn ℝ 3 (d ε) (Jε ε) ∧
      (∀ (ΩF rF φF : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ (forwardRadius rbg V₀ ε) (forwardDatum n rbg φbg V₀ ε)
          (domainOfDependence (forwardRadius rbg V₀ ε)) ΩF rF φF →
        0 < rIn → rIn < r ε (uIn, X ε) →
        ∃ ΩS rS φS : ℝ × ℝ → ℝ,
          IsDevelopment 3 Λ rIn (d ε) (domainOfDependence rIn) ΩS rS φS) := by
    intro t Dε
    obtain ⟨hat, ht, hCut, hChart, _, J₁, XL, _, dev, _, hDomain, hLapse, hRad, hScalar,
      hTrace, _⟩ := hSelected ε hε
    have hTraceDev V (hV : V ∈ forwardConeInterval n V₀ ε) :
        dev.radius (t, K ε V) = rbg (t, V) ∧ dev.scalar (t, K ε V) = (1 - ε) * φbg (t, V) := by
      rw [hRad, hScalar]
      exact hTrace V hV
    have hExtPos (p : ℝ × ℝ) (hp : p ∈ Dext) : 0 < partialV Dext rbg p :=
      ((hBg.2.2.1 p hp).2).trans_le (hBg.2.2.1 p hp).1
    obtain ⟨hX, _, _, _, hSlope, _, _⟩ :=
      bn11_prescribedMatchingCone hn hΛ hu.2 hV₀ (show t ∈ Ico uIn 0 from ⟨hat.le, ht⟩)
        hBg.1 hExtPos (Ioo_subset_Icc_self hCut) hChart hTraceDev
    have hVmem : V₀ ∈ forwardConeInterval n V₀ ε :=
      ⟨(b0Vchart_neg ht).le.trans hV₀.le, le_rfl⟩
    have hCutBound : X ε ≤ K ε V₀ :=
      hChart.strictMonoOn.monotoneOn ⟨(b0Vchart_neg ht).le.trans hCut.1.le, hCut.2.le⟩
        hVmem hCut.2.le
    have hFull : kM uIn t (K ε V₀) ⊆ dev.domain := hDomain.ge
    have hSlopeData (v : ℝ) (hv : v ∈ Icc t (K ε V₀)) :
        0 < derivWithin (fun s => (Gcc258.mixedDatum t (phiCenterLog ((1 - ε) * c)) XL (t, s)).1)
          (Icc t (K ε V₀)) v := by
      have hEq (x : ℝ) (hx : x ∈ Icc t (K ε V₀)) :=
        dev.data.2.1 (show (t, x) ∈ dataM uIn t (K ε V₀) from Or.inr ⟨rfl, hx⟩)
      rw [← derivWithin_congr hEq (hEq v hv)]
      exact hSlope v hv
    have hSub : Dε ⊆ dev.domain := fun _ hp =>
      hFull ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hCutBound⟩
    obtain ⟨hSol, hCentre, hPos, _⟩ :=
      bn11_retainedBackwardPiece dev hΛ.le hat hX hCutBound hSub hSlopeData
    have hDiag : (uIn, uIn) ∈ Dε := ⟨le_rfl, hat.le, le_rfl, (hat.trans hX).le⟩
    have hFullRadius := bn10_radialParametrization_of_fullBackwardDevelopment dev hΛ.le
      hat (hX.trans_le hCutBound) (hat.trans hX) hCutBound hDomain hSlopeData
    refine ⟨⟨hat, hat.trans hX, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [hLapse, hRad, hScalar] using hSol
    · simpa only [hRad] using hCentre.radiusZero uIn hDiag
    · intro ξ hξ
      simpa only [hRad] using hPos (uIn, ξ) ⟨le_rfl, hat.le, hξ.1, hξ.2⟩
    · change ContDiffOn ℝ 3 (coneDatum uIn uIn (X ε) (r ε) (φ ε)) (Icc 0 (r ε (uIn, X ε)))
      unfold coneDatum
      simpa only [hRad, hScalar] using hFullRadius.2.2.2.2.2.2
    · intro ΩF rF φF hForward hrIn hMargin
      obtain ⟨_, _, hPosFull, _⟩ := bn11_retainedBackwardPiece dev hΛ.le hat
        (hX.trans_le hCutBound) le_rfl hFull hSlopeData
      have hPosDev (p : ℝ × ℝ) (hp : p ∈ dev.domain) :
          0 < partialV dev.domain dev.radius p := by
        rw [hDomain] at hp ⊢
        exact hPosFull p hp
      have hMono := (MgEndA.mgAppData_radiusV_of_inputs hn hΛ hu.2 hV₀ hBg.1 hBg.2.2.1
        hε.1 ⟨hat.le, ht⟩).1
      obtain ⟨ΩS, rS, φS, hDev⟩ := BNThm.glueRetained dev hat hX hCutBound hDomain hrIn
        (by simpa only [hRad] using hMargin) hPosDev hChart hTraceDev hMono hForward
      exact ⟨ΩS, rS, φS, by simpa only [d, hRad, hScalar] using hDev⟩
  obtain ⟨C, hC, hWhole⟩ :=
    h_BN_05e n hn Λ hΛ η hη uIn huOne V₀ VSharp hVSharp Ωbg rbg φbg K r φ
      εSelected εSelected εSelected εSelected εSelected
      hεSelected hεSelected hεSelected hεSelected hεSelected
      (by
        intro ε hε
        have he : ε ∈ Ioo 0 εStar := by simpa only [εStar, min_self] using hε
        have hSel := starSelected he
        obtain ⟨hI, hS, hE, hEnd⟩ := hGeometry ε hSel
        exact ⟨hI, hS, hE, hEnd, (hRetained ε hSel).2.1⟩)
      ⟨C₀ / 3, by positivity, fun ε hε => (hRegional ε hε).1⟩
      ⟨C₀ / 3, by positivity, fun ε hε => (hRegional ε hε).2.1⟩
      ⟨C₀ / 3, by positivity, fun ε hε => (hRegional ε hε).2.2.1⟩
      ⟨C₀ / 3, by positivity, fun ε hε => (hRegional ε hε).2.2.2⟩ hRadius
  have hWhole' ε (hε : ε ∈ Ioo 0 εStar) := hWhole ε (by simpa only [εStar, min_self] using hε)
  let CRadius := C * |uIn|^(c^2 + 2 - 2 * η)
  have hCRadius : 0 < CRadius := mul_pos hC (Real.rpow_pos_of_pos hAbs.1 _)
  have hError ε (hε : ε ∈ Ioo 0 εStar) w (hw : w ∈ Icc 0 VSharp) :
      |r ε (uIn, K ε (cut ε w)) - rbg (uIn, w)| ≤ CRadius * ε := by
    simpa only [CRadius, mul_right_comm C] using (hWhole' ε hε).2 w hw
  obtain ⟨_, _, _, hrIn, hμ, hε₂, _, _, hMargin, _, hChart⟩ :=
    hBN10 uIn hu V₀ hV₀ V₆ hV₆ Ωbg rbg φbg hBg.1.1 hLower hUpper hrZero
      CRadius hCRadius K εStar ⟨hεStar, (min_le_left _ _).trans (min_le_left _ _)⟩ Ω r φ
      (fun ε hε => (hRetained ε (starSelected hε)).1) hError
  obtain ⟨δ, hδ, hForward⟩ := BNThm.forwardClassical hn hΛ hu.2 hV₀ hBg
  let ε₂ := ((1 / 2) * (κ / 4) * (VSharp - VSharp / 2) * |uIn|^(c^2 + 2)) / CRadius
  have hε₂ : 0 < ε₂ := hε₂
  let ε₀ := min (min (min (eps1 uIn) ε₂) εStar) δ
  have hε₀ : 0 < ε₀ := lt_min (lt_min (lt_min hε₁ hε₂) hεStar) hδ
  have cutoff {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀) : ε ∈ Ioo 0 εStar ∧ ε ≤ ε₂ := by
    have h := hε.2.trans_le (min_le_left _ _)
    exact ⟨⟨hε.1, h.trans_le (min_le_right _ _)⟩,
      h.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have margin {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀) : rIn < R ε (X ε) :=
    (lt_add_of_pos_right rIn hμ).trans_le (hMargin ε (cutoff hε).1 (cutoff hε).2)
  have hMax := h_BN_13 Λ rIn ε₀ (fun lam => d (-lam)) (by
    intro ε hε
    obtain ⟨_, ΩF, rF, φF, hDev⟩ := hForward ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
    simpa only [neg_neg] using (hRetained ε (starSelected (cutoff hε).1)).2.2
      ΩF rF φF hDev hrIn (margin hε))
  have hf : ContDiffOn ℝ 2 f J := by
    have h := ((hBg.2.2.2.2.1 V₀ ⟨hV₀, le_rfl⟩).2.2.1).of_le
      (by decide : (2 : WithTop ℕ∞) ≤ 3)
    change ContDiffOn ℝ 2 (RiiEps.backgroundConeData n uIn V₀ rbg φbg)
      (Icc 0 (rbg (uIn, V₀)))
    unfold RiiEps.backgroundConeData
    unfold B0ChainB.initialScalar B0x287.gaugeF at h
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  refine ⟨ε₀, hε₀, ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _), ?_⟩
  intro ε hε
  have hStar := (cutoff hε).1
  have hSel := starSelected hStar
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hGeometry ε hSel
  have hRegular := (hRetained ε hSel).2.1
  have hMargin' := margin hε
  have hSub : R ε (X ε) ≤ rbg (uIn, V₀) :=
    ((hWhole' ε hStar).1.1 ⟨(hrIn.trans hMargin').le, le_rfl⟩).2
  have hBij := (hChart ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).2.2.1
  have hNeg : -ε ∈ Ioo (-ε₀) 0 := ⟨neg_lt_neg hε.2, neg_lt_zero.mpr hε.1⟩
  obtain ⟨hExists, hFull⟩ := hMax (-ε) hNeg
  simp only [neg_neg] at hExists hFull
  refine ⟨hMargin', (hRegular.of_le (by decide)).mono (Icc_subset_Icc le_rfl hMargin'.le),
    ?_, mainNoncollapsingProposition_convergenceOnCIn_atStandingConstant
      h₁ h₂ h₃ h₄ hrIn hMargin' hSub hRegular hf (hRegional ε hSel), hExists, ?_⟩
  · intro ρ hρ v hv hRadius
    rw [← hRadius]
    exact congrArg (fun w => φ ε (uIn, w)) (hBij.invOn_invFunOn.1 hv)
  · intro D ΩS rS φS hMax
    have hDomain := hFull D ΩS rS φS hMax
    obtain ⟨_, _, _, _, _, _, hCenter, hMass, _⟩ := hMax.1
    exact ⟨hDomain, fun hSingular => hSingular hDomain,
      fun p hp => hCenter p (hDomain.symm ▸ hp),
      fun p hp hpCenter => hMass p (hDomain.symm ▸ hp) hpCenter⟩

end CriticalCollapse.Cond
