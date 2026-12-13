module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Section4.KappaLN
import CriticalCollapse.Proofs.CovRootA.JetRestriction
import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
import CriticalCollapse.Proofs.B0Univ.Wiring
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.Ri211.BndPos

@[expose] public section

namespace CriticalCollapse.Cond.NegativeCut

/- The standing-background and physical-cut arguments for COV-ROOT use
the previously established inputs directly. -/

open Set Filter Topology B0 Elem FrontierBP

set_option autoImplicit false

/-- The interior and exterior radius estimates in the standing background
have the same leading coefficient at the common zero edge. -/
theorem background_coefficient {n : ℕ} (hn : 4 ≤ n)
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
theorem exterior_constant {n : ℕ} {Λ κ CE CI uIn V₀ : ℝ}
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
theorem enlarge_exterior {n : ℕ} {Λ κ C CE CI a V₀ : ℝ}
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

open Set Function B0 BnChainA Elem FrontierBP

set_option autoImplicit false

theorem exterior_slope_restrict
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ : ℝ} (hV₀ : 0 < V₀) (hu₁ : uIn₀ ≤ u₁)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    {p : ℝ × ℝ} (hp : p ∈ regionExt u₁ V₀) :
    partialV (regionExt u₁ V₀) rbg p = partialV (regionExt uIn₀ V₀) rbg p := by
  have hSub : regionExt u₁ V₀ ⊆ regionExt uIn₀ V₀ :=
    fun _ hx => ⟨hu₁.trans hx.1, hx.2⟩
  have hExtSub : regionExt uIn₀ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hx =>
    ⟨hx.1, hx.2.1, (b0Vchart_neg (n := n) hx.2.1).le.trans hx.2.2.1, hx.2.2.2⟩
  have hDiff := (hBg.1.1.2.2.2.1.mono hExtSub).differentiableOn (by norm_num) p (hSub hp)
  exact Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hp hDiff

/-- The outgoing integral coordinate on the selected cone attains the D6 width.
Its inverse maps the entire closed exterior interval to the physical labels. -/
theorem cut_chart
    {n : ℕ} {Λ κ CE CI uIn₀ V₀ u₁ ε : ℝ}
    (huIn₀ : -1 < uIn₀) (hV₀ : 0 < V₀) (hu₁ : u₁ ∈ Ioo uIn₀ 0)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg)
    (hε : ε ∈ Ioc 0 (min 1 (eps1 u₁))) :
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₀
    let T := bnTildeV n u₁ V₀ Ωbg rbg ε
    0 < VSharp ∧ 2 * VSharp ≤ T V₀ ∧
      invFunOn T (Icc 0 V₀) 0 = 0 ∧
      ∀ w ∈ Icc 0 VSharp,
        invFunOn T (Icc 0 V₀) w ∈ Icc 0 V₀ ∧ T (invFunOn T (Icc 0 V₀) w) = w := by
  intro κ₁ VSharp T
  have hCE : 0 < CE := hBg.2.2.2.2.2.2.1
  have hp₀ : (u₁, (0 : ℝ)) ∈ regionExt uIn₀ V₀ := ⟨hu₁.1.le, hu₁.2, le_rfl, hV₀.le⟩
  have hκ : 0 < κ := by
    have h := (hBg.2.2.1 _ hp₀).2
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp
      (pos_of_mul_pos_left h (by positivity))
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hSharp : 0 < VSharp := by dsimp [VSharp]; positivity
  have hε₁ := hε.2.trans (min_le_left _ _)
  have ht : uEps ε ∈ Ico u₁ 0 :=
    CovRootB.covKappa_closedCone hu₁.2 (huIn₀.trans hu₁.1) hε.1
      (hε.2.trans (min_le_right _ _))
  have hExtSub : regionExt u₁ V₀ ⊆ b0P n uIn₀ V₀ := fun _ hx =>
    ⟨hu₁.1.le.trans hx.1, hx.2.1, (b0Vchart_neg (n := n) hx.2.1).le.trans hx.2.2.1, hx.2.2.2⟩
  have hMem (V : ℝ) (hV : V ∈ Icc 0 V₀) : (uEps ε, V) ∈ regionExt u₁ V₀ :=
    ⟨ht.1, ht.2, hV⟩
  have hOld (V : ℝ) (hV : V ∈ Icc 0 V₀) : (uEps ε, V) ∈ regionExt uIn₀ V₀ :=
    ⟨hu₁.1.le.trans ht.1, ht.2, hV⟩
  have hDer := bn10i_coordinate_derivative (n := n) hV₀ ht (hBg.1.1.2.2.1.mono hExtSub)
    (hBg.1.1.2.2.2.1.mono hExtSub)
    (fun V hV => hBg.1.1.2.2.2.2.2.1 _ (hExtSub (hMem V hV)))
    (fun V hV => by
      rw [exterior_slope_restrict hV₀ hu₁.1.le hBg (hMem V hV)]
      exact (hBg.2.2.1 _ (hOld V hV)).2.trans_le (hBg.2.2.1 _ (hOld V hV)).1)
  have hLower (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      κ₁ ≤ bnTildeJacobian n u₁ V₀ Ωbg rbg ε V := by
    let U := |uEps ε|
    let q := b0c n ^ 2
    have hU : 0 < U := abs_pos.mpr ht.2.ne
    obtain ⟨_, _, _, _, _, _, _, _, _, hRadiusRow, _, _, hLapseLo, hLapseHi, _⟩ :=
      hBg.2.2.2.2.2.2.2.2 _ (hOld V hV)
    have hRupper : partialV (regionExt uIn₀ V₀) rbg (uEps ε, V) ≤ CE * U^(q + 2) := by
      apply (le_abs_self _).trans
      simpa only [U, q, Function.iterate_one, Nat.cast_one, one_mul, add_assoc, one_add_one_eq_two]
        using hRadiusRow 1 (by norm_num)
    have hBase :=
      (bn10i_base_comparison hU hκ hCE hLapseLo hLapseHi (hBg.2.2.1 _ (hOld V hV)).1 hRupper).1
    have hA : 0 < κ / (2 * CE) := by positivity
    have hFactor : 0 ≤ ε * (2 - ε) := mul_nonneg hε.1.le (by linarith)
    have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (κ / (2 * CE)) * U^(q + 2)) hBase hFactor
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hU.le, bn10i_cutoff_power hε.1 q] at hPow
    have hNum := (CovRootB.covKappa_powerBounds (CE := CE) hA hε.1 hε₁
      (show 0 ≤ q + 2 by dsimp [q]; positivity) le_rfl
      (show κ / (2 * CE) ≤ 2 * κ * CE by
        have hCE₁ := exterior_constant (hu₁.1.trans hu₁.2) hV₀ hBg
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hCE₁),
          mul_nonneg (mul_nonneg hκ.le hCE.le) (sub_nonneg.mpr hCE₁)])).1
    unfold bnTildeJacobian
    rw [exterior_slope_restrict hV₀ hu₁.1.le hBg (hMem V hV)]
    exact hNum.trans hPow
  have hCont : ContinuousOn T (Icc 0 V₀) := fun V hV =>
    (hDer V hV).1.continuousWithinAt
  have hDerivative (V : ℝ) (hV : V ∈ Ioo 0 V₀) :
      HasDerivAt T (bnTildeJacobian n u₁ V₀ Ωbg rbg ε V) V :=
    (hDer V ⟨hV.1.le, hV.2.le⟩).1.hasDerivAt (Icc_mem_nhds hV.1 hV.2)
  have hT₀ : T 0 = 0 := by simp [T, bnTildeV]
  obtain ⟨V, hV, hMean⟩ := exists_deriv_eq_slope T hV₀ hCont
    (fun x hx => (hDerivative x hx).differentiableAt.differentiableWithinAt)
  rw [(hDerivative V hV).deriv, hT₀, sub_zero, sub_zero] at hMean
  have hWidth : κ₁ * V₀ ≤ T V₀ := by
    apply (le_div_iff₀ hV₀).mp
    rw [← hMean]
    exact hLower V ⟨hV.1.le, hV.2.le⟩
  have hSharp_le : VSharp ≤ κ₁ * V₀ / 2 := min_le_left _ _
  have hMono : StrictMonoOn T (Icc 0 V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 V₀) hCont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hDerivative x hx).deriv]
    exact hκ₁.trans_le (hLower x ⟨hx.1.le, hx.2.le⟩)
  have hLive : 2 * VSharp ≤ T V₀ := by linarith
  refine ⟨hSharp, hLive, ?_, ?_⟩
  · have hInv := hMono.injOn.leftInvOn_invFunOn
      (show (0 : ℝ) ∈ Icc 0 V₀ from ⟨le_rfl, hV₀.le⟩)
    simpa only [hT₀] using hInv
  · intro w hw
    have hw' : w ∈ Icc (T 0) (T V₀) := ⟨hT₀.symm ▸ hw.1, by linarith [hw.2]⟩
    have hImage := intermediate_value_Icc hV₀.le hCont hw'
    exact ⟨invFunOn_mem hImage, invFunOn_eq hImage⟩

open Set Function B0 B0x287 B0ChainB DoubleNull FrontierBP Geom LocRi191

set_option autoImplicit false

/-- A full backward member with the prescribed top radius supplies the retained
classical solution, centre radius and outgoing slope used by COV-CUTm. -/
theorem retained_cut_on_domain
    {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI a u t V₀ W : ℝ} (hΛ : Λ < 0)
    (hau : a ≤ u) (hut : u < t) (ht : t < 0) (hW : W ∈ Ioo 0 V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI a V₀ Ωbg rbg φbg)
    {K J : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K (invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀))
      centerLine A Ωd rd φd)
    (hFull : dev.domain = kM u t (K V₀))
    (hTop : ∀ V ∈ Icc (b0VGamma n t) V₀, dev.radius (t, K V) = rbg (t, V)) :
    let D := kM u t (K W)
    t < K 0 ∧ K 0 < K W ∧
    IsDoubleNullSolution 3 Λ D dev.lapse dev.radius dev.scalar ∧
    dev.radius (u, u) = 0 ∧
    ∀ p ∈ D, 0 < partialV D dev.radius p := by
  intro D
  let I := Icc (b0VGamma n t) V₀
  let S := Icc t (K V₀)
  let Q := kM u t (K V₀)
  have hV₀ : 0 < V₀ := hW.1.trans hW.2
  have ht0 := b0Vchart_neg (n := n) ht
  have h0I : 0 ∈ I := ⟨ht0.le, hV₀.le⟩
  have hWI : W ∈ I := ⟨ht0.le.trans hW.1.le, hW.2.le⟩
  have hStart : t < K 0 :=
    (hK.mapsTo (show b0VGamma n t ∈ I from ⟨le_rfl, ht0.le.trans hV₀.le⟩)).1.trans_lt
      (hK.strictMonoOn ⟨le_rfl, ht0.le.trans hV₀.le⟩ h0I ht0)
  have hCut : K 0 < K W := hK.strictMonoOn h0I hWI hW.1
  have hEnd : K W ≤ K V₀ := (hK.mapsTo hWI).2
  have hTopWidth : t < K V₀ := (hStart.trans hCut).trans_le hEnd
  have htBg : t ∈ Ico a 0 := ⟨hau.trans hut.le, ht⟩
  have hBgOnCone := CovRootA.covRestrictDerived_sol_of_inputs hn htBg hV₀ hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV₀ hBg.1 hBg.2.2.1 htBg
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ ht hBgOnCone hExt hV₀
  have hBgSlope (V : ℝ) (hV : V ∈ I) : 0 < partialV (b0P n t V₀) rbg (t, V) := by
    obtain ⟨hDeriv, hPos⟩ := hGauge.2.1 V hV
    linarith only [hDeriv, hPos]
  have hSol : IsDoubleNullSolution 3 Λ Q dev.lapse dev.radius dev.scalar := by
    simpa only [hFull] using dev.solution
  have hTraceBg (V : ℝ) (hV : V ∈ I) : (t, V) ∈ b0P n t V₀ := ⟨le_rfl, ht, hV⟩
  have hTraceDev (v : ℝ) (hv : v ∈ S) : (t, v) ∈ Q := ⟨hut.le, le_rfl, hv⟩
  have hTopSlope (v : ℝ) (hv : v ∈ S) : 0 < partialV Q dev.radius (t, v) := by
    let V := invFunOn K I v
    have hV : V ∈ I := hK.mapsTo_inv hv
    have hKv : K V = v := hK.rightInvOn hv
    have hDerivBg := GammaCe.trace_hasDerivWithinAt hTraceBg
      (hBgOnCone.1.2.2.2.1.differentiableOn (by norm_num) _ (hTraceBg V hV))
    have hKV : K V ∈ S := hK.mapsTo hV
    have hDerivDev := GammaCe.trace_hasDerivWithinAt hTraceDev
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hTraceDev (K V) hKV))
    have hComp := hDerivDev.comp V (hJ V).1.hasDerivWithinAt hK.mapsTo
    have hAgree := hComp.congr (fun x hx => (hTop x hx).symm) (hTop V hV).symm
    have hUnique := uniqueDiffOn_Icc (ht0.trans hV₀) V hV
    have hEq := (hDerivBg.derivWithin hUnique).symm.trans (hAgree.derivWithin hUnique)
    have hPositive := hBgSlope V hV
    rw [hEq, hKv] at hPositive
    exact (mul_pos_iff_of_pos_right (hJ V).2).mp hPositive
  have hSlope (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < partialV Q dev.radius p := by
    let w := min t p.2
    have hpw : p.1 ≤ w := le_min hp.2.1 hp.2.2.1
    have hSegment (s : ℝ) (hs : s ∈ Icc p.1 w) : (s, p.2) ∈ Q :=
      ⟨hp.1.trans hs.1, hs.2.trans (min_le_left _ _),
        hs.2.trans (min_le_right _ _), hp.2.2.2⟩
    have hRadius (s : ℝ) (hs : s ∈ Icc p.1 w) : 0 ≤ dev.radius (s, p.2) := by
      have hMem : (s, p.2) ∈ dev.domain := hFull.symm ▸ hSegment s hs
      by_cases he : s = p.2
      · exact (dev.centre _ ⟨hMem, he⟩).1.ge
      · exact (dev.positive _ hMem he).le
    have hEndpoint : 0 < partialV Q dev.radius (w, p.2) := by
      rcases le_total t p.2 with h | h
      · rw [show w = t from min_eq_left h]
        exact hTopSlope _ ⟨h, hp.2.2.2⟩
      · have hw : w = p.2 := min_eq_right h
        have hC := (dev.centre (w, p.2) ⟨hFull.symm ▸ hSegment w ⟨hpw, le_rfl⟩, hw⟩).2.1
        rw [hFull] at hC
        rw [hC]
        norm_num
    exact hEndpoint.trans_le (Ri211.bndPos_segment hSol hΛ.le hpw hSegment hRadius)
  have hSub : D ⊆ Q := fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hEnd⟩
  have hUnique : UniqueDiffOn ℝ D := gtContU_uniqueDiff_kM hut (hStart.trans hCut)
  have hCenter : (u, u) ∈ Q := ⟨le_rfl, hut.le, le_rfl, (hut.trans hTopWidth).le⟩
  refine ⟨hStart, hCut, Model2.isDoubleNullSolution_mono hSol hSub hUnique,
    (dev.centre _ ⟨hFull.symm ▸ hCenter, rfl⟩).1, ?_⟩
  intro p hp
  rw [Model2.partialV_subset hSub hUnique hp
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))]
  exact hSlope _ (hSub hp)

/-- A full backward member with the prescribed top radius supplies the retained
classical solution, centre radius and outgoing slope used by COV-CUTm. -/
theorem retained_cut
    {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI a u t V₀ W : ℝ} (hΛ : Λ < 0)
    (hau : a ≤ u) (hut : u < t) (ht : t < 0) (hW : W ∈ Ioo 0 V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI a V₀ Ωbg rbg φbg)
    {K J : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K (invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀))
      centerLine A Ωd rd φd)
    (hFull : dev.domain = kM u t (K V₀))
    (hTop : ∀ V ∈ Icc (b0VGamma n t) V₀, dev.radius (t, K V) = rbg (t, V)) :
    let D := kM u t (K W)
    t < K 0 ∧ K 0 < K W ∧
    IsDoubleNullSolution 3 Λ D dev.lapse dev.radius dev.scalar ∧
    dev.radius (u, u) = 0 ∧
    ∀ v ∈ Icc u (K W), 0 < partialV D dev.radius (u, v) := by
  obtain ⟨hStart,hCut,hSol,hZero,hPos⟩ :=
    retained_cut_on_domain hn hΛ hau hut ht hW hBg hK hJ dev hFull hTop
  exact ⟨hStart,hCut,hSol,hZero,fun v hv => hPos (u,v) ⟨le_rfl,hut.le,hv⟩⟩

end CriticalCollapse.Cond.NegativeCut
