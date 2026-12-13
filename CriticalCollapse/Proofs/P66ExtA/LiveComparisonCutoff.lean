module

public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism
public import CriticalCollapse.Proofs.P66ExtA.ForwardRange
public import CriticalCollapse.Proofs.P66ExtA.NativePrescribedCoverage

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 Elem BnChainA DoubleNull Geom LocRi191

set_option autoImplicit false

/-- The two COV-KAPPA coefficients of the live D6 cutter follow from
the radius asymptotic and the standing lapse estimates on the original
background. The derivative uses the original closed outgoing interval. -/
theorem exteriorLiveCutoff_chartBounds
    {n : ℕ} (hn : 4 ≤ n) {a V₀ ε κ CE : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hε : ε ∈ Ioc 0 1) (hκ : 0 < κ) (hCE : 0 < CE)
    (hcut : uEps ε ∈ Ico a 0)
    (hsmall : |a| ≤ min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n))))
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hlapse : ∀ p ∈ regionExt a V₀,
      CE⁻¹*|p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ CE*|p.1|^(b0c n^2))
    (hasym : ∀ p ∈ regionExt a V₀,
      |partialV (regionExt a V₀) r p-κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) :
    let F := bnTildeV n a V₀ Ω r ε
    let V := Function.invFunOn F (Icc 0 V₀)
    0 < F V₀ ∧ IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 (F V₀)) ∧
    ∀ v ∈ Icc 0 V₀,
      min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2)) ≤ derivWithin F (Icc 0 V₀) v ∧
      derivWithin F (Icc 0 V₀) v ≤ max 1 (2*κ*CE)*(2 : ℝ)^(-(b0c n^2+2)) := by
  intro F V
  let u := uEps ε
  let q := b0c n^2
  have hu : 0 < |u| := abs_pos.mpr hcut.2.ne
  have ha : a < 0 := hcut.1.trans_lt hcut.2
  have hAbs : |u| ≤ |a| := by
    rw [abs_of_neg hcut.2, abs_of_neg ha]
    exact neg_le_neg hcut.1
  have hβ : 0 < 2-b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  have hCoef := B0x287.b0Extpos_threshold hκ hCE hβ (abs_nonneg u)
    (hAbs.trans (hsmall.trans (min_le_right _ _)))
  have hPow : 0 < |u|^(q+2) := Real.rpow_pos_of_pos hu _
  have hLapse (v : ℝ) (hv : v ∈ Icc 0 V₀) :=
    hlapse (u,v) ⟨hcut.1,hcut.2,hv.1,hv.2⟩
  have hLapsePos (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < Ω (u,v) :=
    (mul_pos (inv_pos.mpr hCE) (Real.rpow_pos_of_pos hu _)).trans_le (hLapse v hv).1
  have hRadius (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      κ/4*|u|^(q+2) ≤ partialV (regionExt a V₀) r (u,v) ∧
      partialV (regionExt a V₀) r (u,v) ≤ κ*|u|^(q+2) := by
    have hErr := abs_le.mp (hasym (u,v) ⟨hcut.1,hcut.2,hv.1,hv.2⟩)
    change -(CE*|u|^(q+2)*|u|^(2-b0alpha n)) ≤
        partialV (regionExt a V₀) r (u,v)-κ/2*|u|^(q+2) ∧
      partialV (regionExt a V₀) r (u,v)-κ/2*|u|^(q+2) ≤
        CE*|u|^(q+2)*|u|^(2-b0alpha n) at hErr
    have hErr' : CE*|u|^(q+2)*|u|^(2-b0alpha n) ≤ κ/4*|u|^(q+2) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hCoef hPow.le
    constructor <;> linarith only [hErr.1,hErr.2,hErr',mul_pos hκ hPow]
  have hRadiusPos (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      0 < partialV (regionExt a V₀) r (u,v) :=
    (mul_pos (by positivity) hPow).trans_le (hRadius v hv).1
  obtain ⟨hW, hDiff⟩ := bnc02_tildeV_C4_diffeomorphism (n := n)
    hV₀ hε.1 hcut hΩ hr hLapsePos hRadiusPos
  refine ⟨hW,hDiff,?_⟩
  have hDer := bn10i_coordinate_derivative (n := n) hV₀ hcut hΩ hr hLapsePos hRadiusPos
  intro v hv
  rw [(hDer v hv).2]
  let R := partialV (regionExt a V₀) r (u,v)
  have hLo : κ/(2*CE)*|u|^(q+2) ≤ 2*|u|^q/(Ω (u,v)/R) := by
    rw [div_div_eq_mul_div]
    apply (le_div_iff₀ (hLapsePos v hv)).2
    calc
      κ/(2*CE)*|u|^(q+2)*Ω (u,v) ≤ κ/(2*CE)*|u|^(q+2)*(CE*|u|^q) := by
        gcongr
        exact (hLapse v hv).2
      _ = 2*|u|^q*(κ/4*|u|^(q+2)) := by field_simp; ring
      _ ≤ 2*|u|^q*R := by
        gcongr
        exact (hRadius v hv).1
  have hHi : 2*|u|^q/(Ω (u,v)/R) ≤ 2*κ*CE*|u|^(q+2) := by
    rw [div_div_eq_mul_div]
    apply (div_le_iff₀ (hLapsePos v hv)).2
    calc
      2*|u|^q*R ≤ 2*|u|^q*(κ*|u|^(q+2)) := by
        gcongr
        exact (hRadius v hv).2
      _ = 2*κ*CE*|u|^(q+2)*(CE⁻¹*|u|^q) := by field_simp
      _ ≤ 2*κ*CE*|u|^(q+2)*Ω (u,v) := by
        gcongr
        exact (hLapse v hv).1
  exact forwardPower_source_range hε.1 hε.2 (by positivity)
    (by simp [u, abs_uEps, neg_div]) (by positivity) (by positivity) hLo hHi


/-- D6-CUTOFFS. The cutoffs are functions of the fixed background
parameters. All cone radii are evaluated in that same background. -/
theorem exteriorLiveCutoff_backgroundData
    {n : ℕ} {a V₀ κ CE : ℝ} {r : ℝ × ℝ → ℝ}
    (ha : a < 0) (hV₀ : 0 < V₀) (hκ : 0 < κ) (hCE : 0 < CE)
    (hr : ∀ p ∈ regionExt a V₀, |p.1|/2 ≤ r p) :
    let κ₁ := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))
    ∃ V₆ T Vflat r₀ : ℝ, ∃ ρstar vstar rIn : ℝ → ℝ,
      V₆ = V₀ ∧ T = min (κ₁*V₀/2) V₆ ∧ T = κ₁*V₀/2 ∧
      Vflat = T/2 ∧ Vflat ∈ Ioo (0 : ℝ) V₀ ∧
      r₀ = r (a,Vflat) ∧ 0 < r₀ ∧
      ∀ u ∈ Ico a 0, ρstar u = r (u,0) ∧ vstar u = 2*ρstar u ∧ rIn u = r (u,Vflat) := by
  intro κ₁
  let T := κ₁*V₀/2
  let Vflat := T/2
  have hκ₁ : 0 < κ₁ := mul_pos (lt_min one_pos (by positivity))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hκ₁le : κ₁ ≤ 1 := by
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 4)
      (by nlinarith [sq_nonneg (b0c n)] : -(b0c n^2+2) ≤ 0)
    exact (mul_le_mul (min_le_left _ _) hpow (by positivity) zero_le_one).trans_eq (by ring)
  have hT : T ∈ Ioo (0 : ℝ) V₀ := ⟨by positivity, by
    dsimp [T]
    nlinarith only [mul_le_of_le_one_left hV₀.le hκ₁le,hV₀]⟩
  have hFlat : Vflat ∈ Ioo (0 : ℝ) V₀ := ⟨by positivity, by dsimp [Vflat]; linarith [hT.2]⟩
  have hRadius : 0 < r (a,Vflat) :=
    (half_pos (abs_pos.mpr ha.ne)).trans_le (hr (a,Vflat) ⟨le_rfl,ha,hFlat.1.le,hFlat.2.le⟩)
  exact ⟨V₀,T,Vflat,r (a,Vflat),(fun u => r (u,0)),(fun u => 2*r (u,0)),
    (fun u => r (u,Vflat)),rfl,(min_eq_left hT.2.le).symm,rfl,rfl,hFlat,rfl,hRadius,
    fun _ _ => ⟨rfl,rfl,rfl⟩⟩

/-- EXTE-CLOSE §2. At the live D6 half-width, the source integral has
its original inverse and both developments cover the comparison domain
once the perturbed development reaches the corner at half the original
old-coordinate width. The old coordinate of each comparison point
is at most this half-width. -/
theorem exteriorCommonRectangle_at_live_cutoff
    {n : ℕ} (hn : 4 ≤ n) {a₀ a V₀ ε κ CE : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hε : ε ∈ Ioc 0 1) (hκ : 0 < κ) (hCE : 0 < CE)
    (ha : a₀ ≤ a) (hcut : uEps ε ∈ Ico a 0)
    (hsmall : |a₀| ≤ min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n))))
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a₀ V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a₀ V₀))
    (hlapse : ∀ p ∈ regionExt a₀ V₀,
      CE⁻¹*|p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ CE*|p.1|^(b0c n^2))
    (hasym : ∀ p ∈ regionExt a₀ V₀,
      |partialV (regionExt a₀ V₀) r p-κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n))
    {H Hi : ℝ → ℝ} (hH : IsIncrDiffeoOn 4 H Hi (Icc 0 V₀) (Icc (H 0) (H V₀)))
    (hbH : uEps ε ≤ H 0)
    {Dε : Set (ℝ × ℝ)} (hPast : IsBPast (kM a (uEps ε) (H V₀)) Dε)
    (hHalf : (a,H (V₀/2)) ∈ Dε) :
    let κ₁ := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))
    let T := κ₁*V₀/2
    let F := bnTildeV n a₀ V₀ Ω r ε
    let V := Function.invFunOn F (Icc 0 V₀)
    0 < T ∧ T < V₀ ∧ 2*T ≤ F V₀ ∧ T < F V₀ ∧
    kR a (uEps ε) 0 T ⊆ b0P n a₀ V₀ ∩
      outgoingChartDomain (Icc a (uEps ε)) (Icc 0 (F V₀)) (H ∘ V) Dε ∧
    MapsTo V (Icc 0 T) (Icc 0 (V₀/2)) ∧
    RightInvOn V F (Icc 0 T) ∧
    ∀ w ∈ Icc 0 T, ∃! v, v ∈ Icc 0 V₀ ∧ F v = w := by
  intro κ₁ T F V
  obtain ⟨hW,hChart,hDer⟩ := exteriorLiveCutoff_chartBounds hn hV₀ hε hκ hCE
    ⟨ha.trans hcut.1,hcut.2⟩ hsmall hΩ hr hlapse hasym
  have hκ₁ : 0 < κ₁ := mul_pos (lt_min one_pos (by positivity))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hκ₁le : κ₁ ≤ 1 := by
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 4)
      (by nlinarith [sq_nonneg (b0c n)] : -(b0c n^2+2) ≤ 0)
    exact (mul_le_mul (min_le_left _ _) hpow (by positivity) zero_le_one).trans_eq (by ring)
  have hT : 0 < T := div_pos (mul_pos hκ₁ hV₀) two_pos
  have hTV : T < V₀ := by
    dsimp [T]
    nlinarith only [mul_le_of_le_one_left hV₀.le hκ₁le,hV₀]
  have hDerivative (v : ℝ) (hv : v ∈ interior (Icc 0 V₀)) : κ₁ ≤ deriv F v := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact (hDer v (interior_subset hv)).1
  have hZero : F 0 = 0 := intervalIntegral.integral_same
  have hForwardLower (v : ℝ) (hv : v ∈ Icc 0 V₀) : κ₁*v ≤ F v := by
    have hMargin := (convex_Icc (0 : ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
      hChart.contDiffOn.continuousOn
      (hChart.contDiffOn.differentiableOn (by norm_num) |>.mono interior_subset)
      hDerivative 0 ⟨le_rfl,hV₀.le⟩ v hv hv.1
    change κ₁ * (v - 0) ≤ F v - F 0 at hMargin
    simpa only [hZero,sub_zero] using hMargin
  have hTwice : 2*T ≤ F V₀ := by
    dsimp [T]
    linarith only [hForwardLower V₀ ⟨hV₀.le,le_rfl⟩]
  have hTW : T < F V₀ := by linarith only [hTwice,hT]
  have hRight : RightInvOn V F (Icc 0 T) := fun w hw =>
    hChart.rightInvOn (show w ∈ Icc 0 (F V₀) from ⟨hw.1,hw.2.trans hTW.le⟩)
  have hInv (w : ℝ) (hw : w ∈ Icc 0 T) : V w ∈ Icc 0 V₀ :=
    hChart.mapsTo_inv (show w ∈ Icc 0 (F V₀) from ⟨hw.1,hw.2.trans hTW.le⟩)
  have hMap : MapsTo V (Icc 0 T) (Icc 0 (V₀/2)) := by
    intro w hw
    refine ⟨(hInv w hw).1,?_⟩
    have h := ((hForwardLower _ (hInv w hw)).trans_eq (hRight hw)).trans hw.2
    apply (le_of_mul_le_mul_left ?_ hκ₁)
    convert h using 1
    dsimp [T]
    ring
  have hBg : Ico a 0 ×ˢ Icc 0 V₀ ⊆ b0P n a₀ V₀ := fun p hp =>
    ⟨ha.trans hp.1.1,hp.1.2,(b0Vchart_neg hp.1.2).le.trans hp.2.1,hp.2.2⟩
  refine ⟨hT,hTV,hTwice,hTW,?_,hMap,hRight,?_⟩
  · intro p hp
    have hHp := hH.mapsTo (hInv p.2 hp.2)
    have hHalfmem : V₀ / 2 ∈ Icc 0 V₀ := ⟨by positivity,by linarith only [hV₀]⟩
    have hHUpper := hH.strictMonoOn.monotoneOn (hInv p.2 hp.2) hHalfmem (hMap hp.2).2
    refine ⟨hBg ⟨⟨hp.1.1,hp.1.2.trans_lt hcut.2⟩,hp.2.1,hp.2.2.trans hTV.le⟩,?_⟩
    refine ⟨⟨hp.1,hp.2.1,hp.2.2.trans hTW.le⟩,?_⟩
    exact hPast.2 _ hHalf _ ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbH.trans hHp.1),hHp.2⟩
      ⟨hp.1.1,hHUpper⟩
  · intro w hw
    exact ⟨V w,⟨hInv w hw,hRight hw⟩,
      fun v hv => hChart.strictMonoOn.injOn hv.1 (hInv w hw) (hv.2.trans (hRight hw).symm)⟩

end CriticalCollapse.P66ExtA
