module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Section4.KappaLN
import CriticalCollapse.Proofs.CovRootA.JetRestriction
import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 Elem FrontierBP

set_option autoImplicit false

/-- The interior and exterior radius estimates in the standing background
have the same leading coefficient at the common zero edge. -/
theorem COV_ROOT_background_coefficient {n : ℕ} (hn : 4 ≤ n)
    {Λ κ CE CI uIn V₀ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn V₀ Ω r φ) :
    κ = kappaLN n (b0c n) Λ := by
  let P := b0P n uIn V₀
  let D := toUV n '' B0.regionII n Λ uIn
  let E := regionExt uIn V₀
  let q := b0c n ^ 2
  let κ₀ := kappaLN n (b0c n) Λ
  let a (u : ℝ) := |u| ^ (q + 2)
  let b (u : ℝ) := |u| ^ (2 - b0alpha n)
  let d (u V : ℝ) := (n : ℝ) * |V| ^ (2 * n - 1) + κ₀ / 2 * a u
  obtain ⟨hSol, _, _, _, _, _, _, hRegion, hExterior⟩ := hBg
  obtain ⟨_, hInterior, _⟩ := hRegion
  have hnReal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 2 * n - 1 ≠ 0 := by omega
  have hexponent : 2 * (n : ℝ) - 1 - 2 * (n : ℝ) * q = 0 := by
    dsimp [q]
    rw [b0c_sq_eq n hn]
    field_simp
    ring
  have hcoefficient : (4 : ℝ) ^ (-2 * q - 1 / 2) = (4 : ℝ) ^ (-2 * q) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : 0 < (4 : ℝ))]
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), ← Real.sqrt_eq_rpow]
    norm_num [div_eq_mul_inv]
  have hd (p : ℝ × ℝ) :
      (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
        (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
        |p.1| ^ (b0c n ^ 2 + 2) = d p.1 p.2 := by
    change (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * q - 1 / 2) *
      (|Λ| / (q + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * q) * a p.1 = _
    rw [hexponent, Real.rpow_zero, mul_one, hcoefficient]
    unfold d κ₀ kappaLN
    dsimp only [q]
    ring
  have hRadius : ContDiffOn ℝ 4 r P := hSol.1.2.2.2.1
  have hPdiff := CovRootA.uniqueDiffOn_b0P hn (uIn := uIn) hV₀
  have hDdiff : UniqueDiffOn ℝ D := (B0x287.s1Region_domain hn (uIn := uIn) hΛ).unique
  have hCentreChart : Continuous (b0VGamma n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos (by omega : 1 ≤ n)).le)).neg
  let U := {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 < p.2 ∧ p.2 < V₀}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (hCentreChart.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
  have hUP : U ⊆ P := fun _ hp => ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩
  have hPE : E ⊆ P := fun _ hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hDerivative : ContinuousOn (partialV P r) P :=
    (Calc.contDiffOn_partialV hPdiff (hRadius.of_le (by norm_num)) :
      ContDiffOn ℝ 0 (partialV P r) P).continuousOn
  have hTrace (u : ℝ) (hu : u ∈ Ioo uIn 0) :
      |partialV E r (u, 0) - κ₀ / 2 * a u| ≤ CI * |κ₀ / 2 * a u| * b u := by
    let L := max (b0VC n Λ u) (b0VGamma n u)
    have hL : L < 0 := max_lt (b0Vchart_neg (b0vC_neg n hΛ hu.2)) (b0Vchart_neg hu.2)
    have hEP : (u, (0 : ℝ)) ∈ E := ⟨hu.1.le, hu.2, le_rfl, hV₀.le⟩
    have hNear : ∀ᶠ V in 𝓝[<] (0 : ℝ), V ∈ Ioo L 0 := Ioo_mem_nhdsLT hL
    have hPoints (V : ℝ) (hV : V ∈ Ioo L 0) : (u, V) ∈ D ∩ P := by
      have hChart := b0Vchart_b0vOfV (n := n) (by omega : 1 ≤ n) hV.2
      have hBack := b0vOfV_neg (n := n) hV.2
      refine ⟨⟨(u, b0vOfV n V), ⟨hu.1.le, hu.2, ?_, hBack⟩, ?_⟩, ?_⟩
      · apply (b0Vchart_le_iff (by omega : 1 ≤ n) (b0vC_neg n hΛ hu.2) hBack).mp
        rw [hChart]
        exact (le_max_left _ _).trans hV.1.le
      · exact Prod.ext rfl hChart
      · exact ⟨hu.1.le, hu.2, (le_max_right _ _).trans hV.1.le, hV.2.le.trans hV₀.le⟩
    have hF : Tendsto (fun V : ℝ => (u, V)) (𝓝[<] 0) (𝓝[P] (u, 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.prodMk_nhds continuousWithinAt_id,
          hNear.mono fun V hV => (hPoints V hV).2⟩
    have hDV := (hDerivative _ (hPE hEP)).tendsto.comp hF
    have hdLim : Tendsto (d u) (𝓝[<] 0) (𝓝 (κ₀ / 2 * a u)) := by
      have hCont : Continuous (d u) := by
        unfold d
        exact (continuous_const.mul (continuous_abs.pow _)).add continuous_const
      have hlim : Tendsto (d u) (𝓝[<] 0) (𝓝 (d u 0)) :=
        hCont.continuousAt.continuousWithinAt
      simpa only [d, abs_zero, zero_pow hpow, mul_zero, zero_add] using hlim
    rw [Model2.partialV_subset hPE (CovRootA.uniqueDiffOn_regionExt hV₀) hEP
      (hRadius.differentiableOn (by norm_num) _ (hPE hEP))]
    apply le_of_tendsto_of_tendsto (hDV.sub hdLim).abs
      ((tendsto_const_nhds.mul hdLim.abs).mul tendsto_const_nhds)
    filter_upwards [hNear] with V hV
    have hp := hPoints V hV
    have hMem : (u, V) ∈ U :=
      ⟨hu.1, hu.2, (le_max_right _ _).trans_lt hV.1, hV.2.trans hV₀⟩
    have hDiff := (hRadius.differentiableOn (by norm_num) _ hp.2).differentiableAt
      (mem_of_superset (hU.mem_nhds hMem) hUP)
    have hEq : partialV D r (u, V) = partialV P r (u, V) := by
      unfold partialV
      rw [hDiff.fderivWithin (hDdiff _ hp.1), hDiff.fderivWithin (hPdiff _ hp.2)]
    have hEst := (hInterior _ hp.1).2.2
    dsimp only at hEst
    rwa [hd (u, V), hEq] at hEst
  have hCompare : ∀ᶠ u in 𝓝[<] (0 : ℝ),
      |κ / 2 - κ₀ / 2| ≤ (CE * |κ / 2| + CI * |κ₀ / 2|) * b u := by
    filter_upwards [Ioo_mem_nhdsLT huIn] with u hu
    have hEdge : (u, (0 : ℝ)) ∈ E := ⟨hu.1.le, hu.2, le_rfl, hV₀.le⟩
    have hExt := (hExterior _ hEdge).2.2.2.2.2.2.2.2.1
    have ha : 0 < a u := Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _
    have hSide : |κ / 2 * a u - partialV E r (u, 0)| ≤ CE * |κ / 2 * a u| * b u := by
      rw [abs_sub_comm (κ / 2 * a u)]
      simpa only [mul_assoc] using hExt
    have hEst := (abs_sub_le (κ / 2 * a u) (partialV E r (u, 0)) (κ₀ / 2 * a u)).trans
      (add_le_add hSide (hTrace u hu))
    rw [← sub_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha] at hEst
    apply (mul_le_mul_iff_of_pos_right ha).mp
    convert hEst using 1
    ring
  have hb : Tendsto b (𝓝[<] 0) (𝓝 0) := by
    have hp := (b0Par_two_sub_alpha n hn).2.1
    have hCont : Continuous b := continuous_abs.rpow_const (fun _ => Or.inr hp.le)
    have hlim : Tendsto b (𝓝[<] 0) (𝓝 (b 0)) := hCont.continuousAt.continuousWithinAt
    simpa only [b, abs_zero, Real.zero_rpow hp.ne'] using hlim
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul hb) hCompare
  rw [mul_zero] at h
  have hEq := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  linarith

/-- The two-sided exterior scalar bounds give the lower bound on `CE`
used by the audited cutoff and threshold interfaces. -/
theorem COV_ROOT_background_exterior_constant {n : ℕ} {Λ κ CE CI uIn V₀ : ℝ}
    (huIn : uIn < 0) (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ CE CI uIn V₀ Ω r φ) : 1 ≤ CE := by
  obtain ⟨_, _, _, _, _, _, hCE, _, hExterior⟩ := hBg
  have hp : (uIn, (0 : ℝ)) ∈ regionExt uIn V₀ := ⟨le_rfl, huIn, le_rfl, hV₀.le⟩
  have hEstimate := hExterior _ hp
  have hPos : 0 < |uIn|⁻¹ := inv_pos.mpr (abs_pos.mpr huIn.ne)
  have hInv : CE⁻¹ ≤ CE := (mul_le_mul_iff_of_pos_right hPos).mp
    (hEstimate.2.2.1.trans hEstimate.2.2.2.1)
  have hSquare : 1 ≤ CE * CE := by
    simpa only [inv_mul_cancel₀ hCE.ne'] using mul_le_mul_of_nonneg_right hInv hCE.le
  by_contra! hlt
  nlinarith only [hSquare, mul_pos (sub_pos.mpr hlt) (show 0 < 1 + CE by positivity)]

/-- The exterior estimate table is monotone in its positive coefficient.
The interior estimates and the supplied fields stay on their original domains. -/
theorem COV_ROOT_background_enlarge_exterior {n : ℕ} {Λ κ C CE CI a V₀ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : C ≤ CE)
    (hBg : IsB0Background n Λ κ C CI a V₀ Ω r φ) :
    IsB0Background n Λ κ CE CI a V₀ Ω r φ := by
  obtain ⟨hSol, hInterior, hExt, hPos, hData, hCI, hCpos, hII, hExterior⟩ := hBg
  have hInv : CE⁻¹ ≤ C⁻¹ := inv_anti₀ hCpos hC
  have upper {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ C * y) : x ≤ CE * y :=
    h.trans (mul_le_mul_of_nonneg_right hC hy)
  have lower {x y : ℝ} (hy : 0 ≤ y) (h : C⁻¹ * y ≤ x) : CE⁻¹ * y ≤ x :=
    (mul_le_mul_of_nonneg_right hInv hy).trans h
  refine ⟨hSol, hInterior, hExt, hPos, hData, hCI, hCpos.trans_le hC, hII, ?_⟩
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17⟩ := hExterior p hp
  exact ⟨lower (by positivity) h1, upper (by positivity) h2, lower (by positivity) h3,
    upper (by positivity) h4, fun j hj hJ => upper (by positivity) (h5 j hj hJ),
    fun j hj hJ => upper (by positivity) (h6 j hj hJ), upper (by positivity) h7,
    upper (by positivity) h8, upper (by positivity) h9,
    fun j hj => upper (by positivity) (h10 j hj), h11.trans hC,
    fun j hj hJ => upper (by positivity) (h12 j hj hJ), lower (by positivity) h13,
    upper (by positivity) h14, upper (by positivity) h15,
    fun j hj hJ => upper (by positivity) (h16 j hj hJ),
    fun j hj hJ => upper (by positivity) (h17 j hj hJ)⟩

end CriticalCollapse.Cond
