module

public import CriticalCollapse.Proofs.P66ExtA.LiveComparisonCutoff
public import CriticalCollapse.Proofs.P66ExtA.NativeStripTrace
public import CriticalCollapse.Proofs.P66ExtA.FullConeCoordinate
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 DoubleNull Elem BnChainA Geom LocRi191 Rrx294

set_option autoImplicit false

/-- EXTE-CLOSE §2 and L.2816. On a full-width exterior development, the
existing D6 cutoff gives a common rectangle. Its inverse data use the
full integral through the negative seam, and the old inverse values
lie below half the original endpoint. -/
theorem exteriorCommonRectangle_fullIntegral
    {n : ℕ} (hn : 4 ≤ n) {a V₀ ε κ CE S : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (hV₀ : 0 < V₀) (hε : ε ∈ Ioc 0 1) (hκ : 0 < κ) (hCE : 0 < CE)
    (hcut : uEps ε ∈ Ico a 0) (hS : S ≤ 0)
    (hsmall : |a| ≤ min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n))))
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (b0P n a V₀))
    (hlapse : ∀ p ∈ regionExt a V₀,
      CE⁻¹*|p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ CE*|p.1|^(b0c n^2))
    (hasym : ∀ p ∈ regionExt a V₀,
      |partialV (regionExt a V₀) r p-κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n))
    {K : ℝ → ℝ} {Dε : Set (ℝ × ℝ)} :
    let b := uEps ε
    let F := tildeV ε (b0c n^2) |b|
      (fun z => Ω (b,z)/partialV (b0P n a V₀) r (b,z))
    let V := Function.invFunOn F (Icc S V₀)
    let W := F V₀
    let T := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))*V₀/2
    IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc (F S) W) →
    outgoingChartDomain (Icc a b) (Icc 0 W) (K ∘ V) Dε = kR a b 0 W →
    0 < T ∧ T < V₀ ∧ 2*T ≤ W ∧ T < W ∧
    kR a b 0 T ⊆ b0P n a V₀ ∩ outgoingChartDomain (Icc a b) (Icc 0 W) (K ∘ V) Dε ∧
    MapsTo V (Icc 0 T) (Icc 0 (V₀/2)) ∧ RightInvOn V F (Icc 0 T) ∧
    ∀ z ∈ Icc 0 T, ∃! v, v ∈ Icc 0 V₀ ∧ F v = z := by
  intro b F V W T hF hDomain
  have ha : a < 0 := hcut.1.trans_lt hcut.2
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  let G := bnTildeV n a V₀ Ω r ε
  have hFG : EqOn F G (Icc (0 : ℝ) V₀) := by
    intro z hz
    unfold F tildeV G bnTildeV
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hz.1] at hx
    have hp : (b,x) ∈ regionExt a V₀ := ⟨hcut.1,hcut.2,hx.1,hx.2.trans hz.2⟩
    have hJet := Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hp
      (hr.differentiableOn (by norm_num) _ (hSub hp))
    unfold bnTildeJacobian
    rw [hJet]
  have hZero : F 0 = 0 := intervalIntegral.integral_same
  obtain ⟨hPositive,_,_⟩ := exteriorPositiveChart_of_full_chart hS hV₀ hF hZero rfl
  obtain ⟨_,hG,hBounds⟩ := exteriorLiveCutoff_chartBounds hn hV₀ hε hκ hCE hcut
    hsmall hΩ (hr.mono hSub) hlapse hasym
  let k := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))
  have hk : 0 < k := mul_pos (lt_min one_pos (by positivity))
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hk1 : k ≤ 1 := by
    have hp := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 4)
      (by nlinarith [sq_nonneg (b0c n)] : -(b0c n^2+2) ≤ 0)
    exact (mul_le_mul (min_le_left _ _) hp (by positivity) zero_le_one).trans_eq (by ring)
  have hT : 0 < T := div_pos (mul_pos hk hV₀) two_pos
  have hTV : T < V₀ := by
    change k*V₀/2 < V₀
    linarith only [mul_le_of_le_one_left hV₀.le hk1,hV₀]
  have hLower (x : ℝ) (hx : x ∈ Icc (0 : ℝ) V₀) : k*x ≤ F x := by
    have hDeriv (v : ℝ) (hv : v ∈ interior (Icc 0 V₀)) : k ≤ deriv G v := by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
      exact (hBounds v (interior_subset hv)).1
    rw [hFG hx]
    have h := (convex_Icc (0 : ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
      hG.contDiffOn.continuousOn
      (hG.contDiffOn.differentiableOn (by norm_num) |>.mono interior_subset) hDeriv
      0 ⟨le_rfl,hV₀.le⟩ x hx hx.1
    change k * (x - 0) ≤ G x - G 0 at h
    have hGzero : G 0 = 0 := intervalIntegral.integral_same
    simpa only [hGzero,sub_zero] using h
  have hTwice : 2*T ≤ W := by
    change 2*(k*V₀/2) ≤ F V₀
    linarith only [hLower V₀ ⟨hV₀.le,le_rfl⟩]
  have hTW : T < W := by linarith only [hTwice,hT]
  have hMap (z : ℝ) (hz : z ∈ Icc 0 T) : V z ∈ Icc 0 V₀ :=
    hPositive.mapsTo_inv ⟨hz.1,hz.2.trans hTW.le⟩
  have hRight : RightInvOn V F (Icc 0 T) :=
    fun z hz => hPositive.rightInvOn ⟨hz.1,hz.2.trans hTW.le⟩
  refine ⟨hT,hTV,hTwice,hTW,?_,?_,hRight,?_⟩
  · rw [hDomain]
    intro p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans_lt hcut.2,
      (b0Vchart_neg (hp.1.2.trans_lt hcut.2)).le.trans hp.2.1,hp.2.2.trans hTV.le⟩,
      ⟨hp.1,hp.2.1,hp.2.2.trans hTW.le⟩⟩
  · intro z hz
    refine ⟨(hMap z hz).1,?_⟩
    have h := ((hLower (V z) (hMap z hz)).trans_eq (hRight hz)).trans hz.2
    apply le_of_mul_le_mul_left _ hk
    change k * V z ≤ k * (V₀/2)
    convert h using 1
    change k * (V₀/2) = k * V₀/2
    ring
  · intro z hz
    exact ⟨V z,⟨hMap z hz,hRight hz⟩,
      fun v hv => hPositive.strictMonoOn.injOn hv.1 (hMap z hz) (hv.2.trans (hRight hz).symm)⟩

end CriticalCollapse.P66ExtA
