module

public import CriticalCollapse.Proofs.NonColl.NativeRegionIComparison
public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius
public import CriticalCollapse.Proofs.NonColl.RetainedFamilyGluing
public import CriticalCollapse.Proofs.NonColl.IntegralFullWidthSource
public import CriticalCollapse.Proofs.NonColl.PhysicalForwardTriangle
public import CriticalCollapse.Proofs.NonColl.PhysicalBondiCharts
public import CriticalCollapse.Proofs.NonColl.SharedPhysicalCone
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Proofs.B0ChainB.Data
public import CriticalCollapse.Proofs.BnChainC.Maximality

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 BnChainB DoubleNull Elem Geom LocRi191 NCData
open scoped Interval

private theorem radial_second_eq {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hP : partialV D r p ≠ 0) :
    BdBondi.radial D r (BdBondi.radial D r φ) p =
      partialV D (partialV D φ) p / (partialV D r p)^2 -
        partialV D (partialV D r) p * partialV D φ p / (partialV D r p)^3 := by
  unfold BdBondi.radial
  rw [Cont180.partialV_div' (hD p hp) hP
    (differentiableWithinAt_partialV hφ hD hp) (differentiableWithinAt_partialV hr hD hp)]
  field_simp

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(TeX L.2399, L.2552–2556), on rays that meet the normalized centre
before the matching cone. On the whole initial segment up to such a ray,
the radius slope is at least one half. Integrating gives a common lower
radius bound without any comparison against the exterior. -/
theorem innerIncomingCone_radiusLower
    {Λ a t b x : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hax : a ≤ x) (hxt : x ≤ t) (hxb : x ≤ b)
    (hSol : IsDoubleNullSolution 3 Λ (kM a t b) Ω r φ)
    (hCentre : HasCenterData (kM a t b) g Ω r φ) :
    (∀ v ∈ Icc a x, 1 / 2 ≤ partialV (kM a t b) r (a,v)) ∧
    (x-a)/2 ≤ r (a,x) := by
  let D := kM a t b
  have hSlice : MapsTo (fun v => (a,v)) (Icc a x) D :=
    fun _ hv => ⟨le_rfl,hax.trans hxt,hv.1,hv.2.trans hxb⟩
  have hSlope (v : ℝ) (hv : v ∈ Icc a x) : 1/2 ≤ partialV D r (a,v) := by
    have hLine (u : ℝ) (hu : u ∈ Icc a v) : (u,v) ∈ D :=
      ⟨hu.1,hu.2.trans (hv.2.trans hxt),hu.2,hv.2.trans hxb⟩
    exact improveA3_partialV_lower (gtContU_solution_two hSol) hΛ hv.1 hLine
      (fun u hu => (hCentre.1 _ (hLine u hu)).1)
      (hCentre.2 _ (hLine v ⟨hv.1,le_rfl⟩) rfl).1
  have hInt := Energy2.integral_partialV_segment (a := a) (b := x) (u := a) hSol.2.1
    (hSol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 r D)
    (fun v hv => hSlice (uIcc_of_le hax ▸ hv))
  have hBound : (∫ _ in a..x, (1/2:ℝ)) ≤ ∫ v in a..x, partialV D r (a,v) := by
    apply intervalIntegral.integral_mono_on hax intervalIntegrable_const
    · apply ContinuousOn.intervalIntegrable_of_Icc hax
      exact (contDiffOn_partialV (n := 0)
        (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hSlice
    · exact hSlope
  have hZero := ((hCentre.1 (a,a) (hSlice ⟨le_rfl,hax⟩)).2.mpr rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul, hInt, hZero] at hBound
  exact ⟨hSlope, by linarith only [hBound]⟩

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §5, TeX L.2552–2556). Transfer the fixed-radius Region I
comparison to within-domain jets of the characteristic data on a common
closed inner interval. The data can be parametrized from longer cones
as long as the inner subintervals reach the same radius. -/
theorem innerIncomingCone_comparison
    {D D₀ : Set (ℝ × ℝ)} {r φ r₀ φ₀ : ℝ × ℝ → ℝ}
    {a l b x l₀ b₀ x₀ R E : ℝ}
    (hx : l < x) (hx₀ : l₀ < x₀) (hxb : x ≤ b) (hxb₀ : x₀ ≤ b₀) (hR : 0 < R)
    (hD : UniqueDiffOn ℝ D) (hD₀ : UniqueDiffOn ℝ D₀)
    (hSlice : MapsTo (fun v => (a,v)) (Icc l b) D)
    (hSlice₀ : MapsTo (fun v => (a,v)) (Icc l₀ b₀) D₀)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hr₀ : ContDiffOn ℝ 3 r₀ D₀) (hφ₀ : ContDiffOn ℝ 2 φ₀ D₀)
    (hSlope : ∀ v ∈ Icc l b, 0 < partialV D r (a,v))
    (hSlope₀ : ∀ v ∈ Icc l₀ b₀, 0 < partialV D₀ r₀ (a,v))
    (hZero : r (a,l) = 0) (hZero₀ : r₀ (a,l₀) = 0)
    (hReach : R ≤ r (a,x)) (hReach₀ : R ≤ r₀ (a,x₀))
    (hPair : ∀ v ∈ Icc l x, ∀ V ∈ Icc l₀ x₀, r (a,v) = r₀ (a,V) →
      |φ (a,v) - φ₀ (a,V)| ≤ E ∧
      |BdBondi.radial D r φ (a,v) - BdBondi.radial D₀ r₀ φ₀ (a,V)| ≤ E ∧
      |(partialV D (partialV D φ) (a,v) / (partialV D r (a,v))^2 -
          partialV D (partialV D r) (a,v) * partialV D φ (a,v) / (partialV D r (a,v))^3) -
        (partialV D₀ (partialV D₀ φ₀) (a,V) / (partialV D₀ r₀ (a,V))^2 -
          partialV D₀ (partialV D₀ r₀) (a,V) * partialV D₀ φ₀ (a,V) /
            (partialV D₀ r₀ (a,V))^3)| ≤ E) :
    let I := Icc 0 R
    let f := coneDatum a l b r φ
    let f₀ := coneDatum a l₀ b₀ r₀ φ₀
    ContDiffOn ℝ 2 f I ∧ ContDiffOn ℝ 2 f₀ I ∧
      ∀ j ≤ 2, ∀ ρ ∈ I, |iteratedDerivWithin j f I ρ - iteratedDerivWithin j f₀ I ρ| ≤ E := by
  intro I f f₀
  have hSub : Icc l x ⊆ Icc l b := Icc_subset_Icc_right hxb
  have hSub₀ : Icc l₀ x₀ ⊆ Icc l₀ b₀ := Icc_subset_Icc_right hxb₀
  obtain ⟨hMono,_,hReg,hJet⟩ := incomingConeBondiJetIdentities (hx.trans_le hxb)
    hD hSlice hr hφ hSlope
  obtain ⟨hMono₀,_,hReg₀,hJet₀⟩ := incomingConeBondiJetIdentities (hx₀.trans_le hxb₀)
    hD₀ hSlice₀ hr₀ hφ₀ hSlope₀
  have hCover : R ≤ r (a,b) :=
    hReach.trans (hMono.monotoneOn (hSub ⟨hx.le,le_rfl⟩) ⟨hx.le.trans hxb,le_rfl⟩ hxb)
  have hCover₀ : R ≤ r₀ (a,b₀) :=
    hReach₀.trans (hMono₀.monotoneOn (hSub₀ ⟨hx₀.le,le_rfl⟩) ⟨hx₀.le.trans hxb₀,le_rfl⟩ hxb₀)
  simp only [hZero] at hReg hJet
  simp only [hZero₀] at hReg₀ hJet₀
  have hRange := (hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (hSlice.mono_left hSub)).image_Icc_of_monotoneOn hx.le (hMono.monotoneOn.mono hSub)
  have hRange₀ := (hr₀.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (hSlice₀.mono_left hSub₀)).image_Icc_of_monotoneOn hx₀.le (hMono₀.monotoneOn.mono hSub₀)
  change (fun v => r (a,v)) '' Icc l x = Icc (r (a,l)) (r (a,x)) at hRange
  change (fun v => r₀ (a,v)) '' Icc l₀ x₀ = Icc (r₀ (a,l₀)) (r₀ (a,x₀)) at hRange₀
  rw [hZero] at hRange
  rw [hZero₀] at hRange₀
  refine ⟨hReg.mono (Icc_subset_Icc_right hCover),hReg₀.mono (Icc_subset_Icc_right hCover₀),?_⟩
  intro j hj ρ hρ
  obtain ⟨v,hv,heq⟩ := show ρ ∈ (fun v => r (a,v)) '' Icc l x by
    rw [hRange]
    exact ⟨hρ.1,hρ.2.trans hReach⟩
  obtain ⟨V,hV,heq₀⟩ := show ρ ∈ (fun v => r₀ (a,v)) '' Icc l₀ x₀ by
    rw [hRange₀]
    exact ⟨hρ.1,hρ.2.trans hReach₀⟩
  have hv' := hSub hv
  have hV' := hSub₀ hV
  obtain ⟨hv₀,hv₁,hv₂⟩ := hJet v hv'
  obtain ⟨hV₀,hV₁,hV₂⟩ := hJet₀ V hV'
  change r (a,v) = ρ at heq
  change r₀ (a,V) = ρ at heq₀
  rw [heq] at hv₀ hv₁ hv₂
  rw [heq₀] at hV₀ hV₁ hV₂
  have h := hPair v hv V hV (heq.trans heq₀.symm)
  rw [mainNoncollapsing_convergenceOnCIn_derivativeRestrict hR hCover hReg hj hρ,
    mainNoncollapsing_convergenceOnCIn_derivativeRestrict hR hCover₀ hReg₀ hj hρ]
  interval_cases j
  · simpa only [iteratedDerivWithin_zero,hv₀,hV₀] using h.1
  · simpa only [hv₁,hV₁] using h.2.1
  · rw [hv₂,hV₂,radial_second_eq hD (hr.of_le (by norm_num)) hφ (hSlice hv')
      (hSlope v hv').ne',radial_second_eq hD₀ (hr₀.of_le (by norm_num)) hφ₀ (hSlice₀ hV')
      (hSlope₀ V hV').ne']
    exact h.2.2

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(TeX L.2399, L.2552–2556), restricted to the central radius interval.
The two coordinate segments from a to a/2 both reach the fixed radius
|a|/8, uniformly as epsilon tends to zero. Apply the prescribed Region I
comparison there. The perturbed datum is taken on the whole lower cone
through its seam endpoint. -/
theorem mainNoncollapsingProposition_innerConeComparison
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) 0, ∃ C > 0,
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ (b0D a) Ω r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n)) Ω r φ →
      ∀ ε ∈ Ioo 0 (min e (eps1 (a/2))),
      let c := b0c n
      let t := uEps ε
      let s := vCurveEps c Λ ε t
      let L := kM a t s
      ∀ (Ωe re φe : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 3 Λ L Ωe re φe →
        HasCenterData L (phiCenterLog (cEps c ε)) Ωe re φe →
        (∀ p ∈ L, 0 < partialV L re p) →
        (∀ v ∈ Icc t s, re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
      let I := Icc 0 (|a|/8)
      let f := coneDatum a a s re φe
      let f₀ := coneDatum a a (a/2) r φ
      |a|/8 < re (a,s) ∧ ContDiffOn ℝ 2 f I ∧ ContDiffOn ℝ 2 f₀ I ∧
        ∀ j ≤ 2, ∀ ρ ∈ I, |iteratedDerivWithin j f I ρ -
          iteratedDerivWithin j f₀ I ρ| ≤ C*ε := by
  obtain ⟨UR,hUR,eR,heR,HR⟩ := mainNoncollapsingProposition_nativeRegionIComparison hn hΛ
  obtain ⟨_,_,K,hK,HK⟩ := RiEps.epsilonCurveCoefficient_bounds hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UR (min UO (1/(2*(1+K))))
  let e := min eR (1/16)
  refine ⟨U,lt_min hUR (lt_min hUO.1 (by positivity)),e,lt_min heR (by norm_num),?_⟩
  intro a ha
  have haR : a ∈ Ico (-UR) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haO : a ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans ha.1,ha.2⟩
  obtain ⟨C,hC,HC⟩ := HR a haR
  refine ⟨C,hC,?_⟩
  intro Ω r φ hSol hCentre ε hε c t s L Ωe re φe hSolE hCentreE hSlopeE hTrace I f f₀
  have haS : |a| ≤ U := by rw [abs_of_neg ha.2]; exact neg_le.mp ha.1
  have ha₁ : -1 < a := by linarith only [haO.1,hUO.2]
  have hhalf : a < a/2 := by linarith only [ha.2]
  have hhalfNeg : a/2 < 0 := div_neg_of_neg_of_pos ha.2 (by norm_num)
  have hhalfT : a/2 < t := ((bn01_between_iff hhalfNeg
    (by linarith only [ha₁,ha.2]) hε.1).2 (hε.2.trans_le (min_le_right _ _))).1
  have ht : t < 0 := uEps_neg hε.1
  have hat := hhalf.trans hhalfT
  have hεa : ε < eps1 a := (bn01_between_iff ha.2 ha₁ hε.1).mp ⟨hat,ht⟩
  have hε16 : ε < 1/16 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc := b0c_sq_eq n hn
  have hce : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  obtain ⟨_,hCurve,_⟩ := HO c hc a haO ε ⟨hε.1,lt_min hε16 hεa⟩
  have hts : t < s := hCurve t ⟨hat.le,le_rfl⟩
  have hHalfCurve : a/2 ≤ vCurveEps c Λ ε a := by
    have hKε := (HK c ε hc hε.1.le hε16.le).2
    have haK : |a| ≤ 1/(2*(1+K)) :=
      haS.trans ((min_le_right _ _).trans (min_le_right _ _))
    have haOne : |a| ≤ 1 := by rw [abs_of_neg ha.2]; linarith only [ha₁]
    have hExponent : (1 : ℝ) ≤ (cEps c ε)^2+1 := by linarith only [sq_nonneg (cEps c ε)]
    have hPower : |a|^((cEps c ε)^2+1) ≤ |a| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr ha.2.ne) haOne hExponent
    have hProd : curveCoeffEps c Λ ε * |a|^((cEps c ε)^2+1) ≤ 1/2 := by
      calc
        _ ≤ K * |a| := mul_le_mul hKε hPower (by positivity) hK.le
        _ ≤ K * (1/(2*(1+K))) := mul_le_mul_of_nonneg_left haK hK.le
        _ ≤ 1/2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          ring_nf
          linarith
    have hSplit : |a|^((cEps c ε)^2+2) = |a|^((cEps c ε)^2+1)*|a| := by
      rw [← Real.rpow_add_one (abs_ne_zero.mpr ha.2.ne)]
      congr 1
      ring
    rw [RrChainA.rrP_curveFormula hce,hSplit,← mul_assoc]
    have h := mul_le_mul_of_nonneg_right hProd (abs_nonneg a)
    rw [abs_of_neg ha.2] at h ⊢
    linarith only [h]
  have hSlice : MapsTo (fun v => (a,v)) (Icc a s) L :=
    fun _ hv => ⟨le_rfl,hat.le,hv.1,hv.2⟩
  have hSlice₀ : MapsTo (fun v => (a,v)) (Icc a (a/2)) (b0D a) :=
    fun _ hv => ⟨le_rfl,hv.1,hv.2.trans_lt hhalfNeg⟩
  have hAxis₀ (u : ℝ) (hu : u ∈ Ico a 0) : (u,u) ∈ b0D a := ⟨hu.1,le_rfl,hu.2⟩
  have hMono₀ := B0.b0Mono hΛ (hSol.2.2.2.1.of_le (by norm_num))
    hSol.2.2.2.2.2.1 (fun p hp => (hSol.2.2.2.2.2.2 p hp).2.1)
    (fun u hu => (hCentre.1 _ (hAxis₀ u hu)).2.mpr rfl)
    (fun u hu => (hCentre.2 _ (hAxis₀ u hu) rfl).1)
  have hZero := (hCentreE.1 (a,a) (hSlice ⟨le_rfl,(hat.trans hts).le⟩)).2.mpr rfl
  have hZero₀ := (hCentre.1 (a,a) (hAxis₀ a ⟨le_rfl,ha.2⟩)).2.mpr rfl
  have hReachE := (innerIncomingCone_radiusLower hΛ.le hhalf.le hhalfT.le
    (hhalfT.trans hts).le hSolE hCentreE).2
  have hReach₀ := (hMono₀ _ (hSlice₀ ⟨hhalf.le,le_rfl⟩)).2.2
  have hR : 0 < |a|/8 := div_pos (abs_pos.mpr ha.2.ne) (by norm_num)
  have hRsmall : |a|/8 < (a/2-a)/2 := by rw [abs_of_neg ha.2]; linarith only [ha.2]
  have hSlope (v : ℝ) (hv : v ∈ Icc a s) := hSlopeE _ (hSlice hv)
  have hSlope₀ (v : ℝ) (hv : v ∈ Icc a (a/2)) : 0 < partialV (b0D a) r (a,v) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hMono₀ _ (hSlice₀ hv)).2.1
  have hMono := (incomingConeBondiJetIdentities (hat.trans hts) hSolE.2.1 hSlice
    (hSolE.2.2.2.1.of_le (by norm_num)) (hSolE.2.2.2.2.1.of_le (by norm_num)) hSlope).1
  have hEnd := hMono.monotoneOn ⟨hhalf.le,(hhalfT.trans hts).le⟩
    ⟨(hat.trans hts).le,le_rfl⟩ (hhalfT.trans hts).le
  refine ⟨hRsmall.trans_le (hReachE.trans hEnd),?_⟩
  apply innerIncomingCone_comparison hhalf hhalf (hhalfT.trans hts).le le_rfl hR
    hSolE.2.1 hSol.2.1 hSlice hSlice₀ (hSolE.2.2.2.1.of_le (by norm_num))
    (hSolE.2.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.1.of_le (by norm_num))
    (hSol.2.2.2.2.1.of_le (by norm_num)) hSlope hSlope₀ hZero hZero₀
    (hRsmall.le.trans hReachE) (hRsmall.le.trans hReach₀)
  intro v hv V hV heq
  have hεR : ε ∈ Ioo 0 (min eR (eps1 a)) :=
    ⟨hε.1,lt_min (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hεa⟩
  exact (HC Ω r φ hSol hCentre ε hεR Ωe re φe hSolE hCentreE hSlopeE hTrace).2
    v V ⟨le_rfl,hat.le,hv.1,hv.2.trans hHalfCurve⟩ (hSlice₀ hV) heq

open B0x287 B0ChainB BnChainA Gcc258 P51x289 RrChainD

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(TeX L.2399–2400), restricted to the central interval of radius |a|/8.
The prescribed full-width backward development induces the scalar
data. Region I controls their C² difference on the inner interval, and
the forward finite-cone result and actual gluing give maximal development
on the full domain of dependence of that interval. -/
theorem mainNoncollapsingProposition_innerNoncollapsingFamily
    {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (Cbg : ℝ) (hCbg : 0 < Cbg) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) Vstar,
    ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →
    (∀ p ∈ regionExt uIn V₀,
        Cbg⁻¹ * |Real.log (-p.1)| ≤ |φ₀ p| ∧ |φ₀ p| ≤ Cbg * |Real.log (-p.1)| ∧
        Cbg⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V₀) φ₀ p| ∧
        |partialU (regionExt uIn V₀) φ₀ p| ≤ Cbg * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] φ₀) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) φ₀))) p| ≤
              Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r₀ p + p.1 / 2| ≤ Cbg * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V₀) r₀ p + 1 / 2| ≤
          Cbg * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V₀) r₀ p - kappaLN n c Λ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          Cbg * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V₀))^[i] r₀) p| ≤
          Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V₀) r₀ p| ≤ Cbg ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V₀))^[i - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) r₀))) p| ≤
              Cbg * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        Cbg⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω₀ p ∧ Ω₀ p ≤ Cbg * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V₀) Ω₀ p| ≤ Cbg * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] (fun q => Real.log (Ω₀ q))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀)
              (partialV (regionExt uIn V₀) (fun q => Real.log (Ω₀ q))))) p| ≤
            Cbg * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) →
    let R := |uIn|/8
    let I := Icc 0 R
    let f₀ := coneDatum uIn (b0VGamma n uIn) V₀ r₀ φ₀
    ContDiffOn ℝ 2 f₀ I ∧
    ∃ ε₀ > 0, ∃ C > 0, ∃ f : ℝ → ℝ → ℝ,
      (∀ ε ∈ Ioo (0:ℝ) ε₀,
        let t := uEps ε
        let s := vCurveEps c Λ ε t
        ∃ K : ℝ → ℝ, ∃ Ω r φ : ℝ × ℝ → ℝ,
          IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
            (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
          IsDoubleNullSolution 3 Λ (kM uIn t (K V₀)) Ω r φ ∧
          (∀ V ∈ Icc (b0VGamma n t) V₀,
            r (t,K V) = r₀ (t,V) ∧ φ (t,K V) = (1-ε)*φ₀ (t,V)) ∧
          f ε = coneDatum uIn uIn s r φ ∧
          EqOn (f ε) (fun ρ => φ (uIn,Function.invFunOn
            (fun v => 2*r (uIn,v)) (Icc uIn (K V₀)) (2*ρ))) I ∧
          ContDiffOn ℝ 2 (f ε) I ∧
          (∀ j ≤ 2, ∀ ρ ∈ I, |iteratedDerivWithin j (f ε) I ρ -
            iteratedDerivWithin j f₀ I ρ| ≤ C * ε) ∧
          (∃ Ω' r' φ', IsMaximalDevelopment 3 Λ R (f ε) (domainOfDependence R) Ω' r' φ') ∧
          ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ R (f ε) D' Ω' r' φ' →
            D' = domainOfDependence R ∧ ¬ FormsSingularity R D' ∧
              (∀ p ∈ D', 0 ≤ r' p ∧ (r' p = 0 ↔ p ∈ centerLine)) ∧
              ∀ p ∈ D', p ∈ centerLine → hawkingMass Λ D' Ω' r' p = 0) ∧
      ∀ τ > 0, ∃ ε ∈ Ioo 0 ε₀, ∀ j ≤ 2, ∀ ρ ∈ I,
        |iteratedDerivWithin j (f ε) I ρ - iteratedDerivWithin j f₀ I ρ| < τ := by
  classical
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs := abs_pos.mpr hΛ.ne
    unfold κ kappaLN
    positivity
  obtain ⟨U,hU,Vstar,hVstar,H⟩ :=
    mainNoncollapsingProposition_integralFullWidth hn hΛ hη hη₁ A hA C_H hCH
  obtain ⟨UF,hUF,VF,hVF,hForward⟩ :=
    bn12_forwardTriangle_on_background n hn Λ κ Cbg hΛ hκ hCbg
  obtain ⟨UR,hUR,eR,heR,hCompare⟩ := mainNoncollapsingProposition_innerConeComparison hn hΛ
  obtain ⟨Us,hUs,es,hes,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let UE := min (1/2) ((κ/(4*Cbg))^(1/(2-b0alpha n)))
  have hUE : 0 < UE := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min U (min UF (min UR (min Us UE))),lt_min hU (lt_min hUF (lt_min hUR (lt_min hUs hUE))),
    min Vstar VF,lt_min hVstar hVF,?_⟩
  intro uIn hu V₀ hV Ω₀ r₀ φ₀ hBG c hData B F₀ hΩlim hRlim hφlim hRows R I f₀
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huAbs : |uIn| ≤ min U (min UF (min UR (min Us UE))) := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have huF := huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huR : uIn ∈ Ico (-UR) 0 := ⟨(neg_le_neg ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))).trans hu.1,hu.2⟩
  have hSubU := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huE := hSubU.trans (min_le_right _ _)
  have huS := hSubU.trans (min_le_left _ _)
  have hSub : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExtSolution := Model2.isDoubleNullSolution_mono hBG.1 hSub
    (CovRootA.uniqueDiffOn_regionExt hV.1)
  have hSelf (f : ℝ × ℝ → ℝ) : EqOn f f (coneC0minus uIn) := fun _ _ => rfl
  have hIn51 := And.intro hExtSolution
    (And.intro (hSelf Ω₀) (And.intro (hSelf r₀) (And.intro (hSelf φ₀) hRows)))
  have hExt := B0ChainB.b0Extpos_of_inputs hn κ Cbg hκ hCbg huE hIn51
  obtain ⟨e,he,hWidths⟩ := H uIn huU V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩
    Ω₀ r₀ φ₀ hBG hExt hData B F₀ hΩlim hRlim hφlim
  obtain ⟨eF,heF,hFullForward⟩ :=
    hForward huF hu.2 hV.1 (hV.2.trans (min_le_right _ _)) hBG hIn51
  obtain ⟨C,hC,hC2⟩ := hCompare uIn huR
  obtain ⟨hPaper,hCenter⟩ := nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV.1 hBG
  have hHalf : uIn/2 ∈ Ioo (-1:ℝ) 0 := by
    have h := huE.trans (min_le_left _ _)
    rw [abs_of_neg hu.2] at h
    constructor <;> linarith only [hu.2,h]
  have heHalf : 0 < eps1 (uIn/2) := by
    unfold eps1
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr hHalf.2.ne),abs_of_neg hHalf.2,one_mul]
    linarith only [hHalf.1]
  let fPaper := coneDatum uIn uIn (uIn/2) (r₀ ∘ toUV n) (φ₀ ∘ toUV n)
  have hBackgroundDatum : EqOn fPaper f₀ I := by
    let S := Icc uIn (uIn/2)
    let J := Icc (b0VGamma n uIn) V₀
    let Rp := fun v => r₀ (uIn,b0Vchart n v)
    have ha : uIn < uIn/2 := by linarith only [hu.2]
    have hMap : MapsTo (b0Vchart n) S J := fun v hv =>
      ⟨(b0Vchart_le_iff (by omega : 1 ≤ n) hu.2 (hv.2.trans_lt hHalf.2)).2 hv.1,
        (b0Vchart_neg (hv.2.trans_lt hHalf.2)).le.trans hV.1.le⟩
    have hGauge := (b0Gauge_fromSolution_of_inputs hn hΛ hu.2
      (show V₀ ∈ Ioc 0 V₀ from ⟨hV.1,le_rfl⟩) hBG hExt).1.1.strictMonoOn
    have hNative : StrictMonoOn (fun V => r₀ (uIn,V)) J := by
      intro V hV W hW hVW
      have h := hGauge hV hW hVW
      change 2*r₀ (uIn,V) < 2*r₀ (uIn,W) at h
      linarith only [h]
    have hMono : StrictMonoOn Rp S := fun v hv w hw hvw =>
      hNative (hMap hv) (hMap hw)
        ((b0Vchart_lt_iff (by omega : 1 ≤ n) (hv.2.trans_lt hHalf.2)
          (hw.2.trans_lt hHalf.2)).2 hvw)
    have hSlice : MapsTo (fun v => (uIn,v)) S (b0D uIn) :=
      fun _ hv => ⟨le_rfl,hv.1,hv.2.trans_lt hHalf.2⟩
    have hReg : ContinuousOn Rp S :=
      ((hPaper 3 (by decide)).2.2.2.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hSlice)
    have hZero : Rp uIn = 0 := (hBG.2.2 uIn ⟨le_rfl,hu.2⟩).1
    have hReach : R ≤ Rp (uIn/2) := by
      have h := (B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hBG _
        (hSlice ⟨ha.le,le_rfl⟩)).2.2
      change (uIn/2-uIn)/2 ≤ Rp (uIn/2) at h
      have hR : R = -uIn/8 := by dsimp [R]; rw [abs_of_neg hu.2]
      linarith only [h,hR,hu.2]
    have hImage := hReg.image_Icc_of_monotoneOn ha.le hMono.monotoneOn
    rw [hZero] at hImage
    intro ρ hρ
    obtain ⟨v,hv,heq⟩ := show ρ ∈ Rp '' S by
      rw [hImage]
      exact ⟨hρ.1,hρ.2.trans hReach⟩
    have hEqNative : r₀ (uIn,b0Vchart n v) = ρ := heq
    have hInv := hMono.injOn.leftInvOn_invFunOn hv
    have hInv₀ := hNative.injOn.leftInvOn_invFunOn (hMap hv)
    rw [heq] at hInv
    rw [hEqNative] at hInv₀
    change φ₀ (uIn,b0Vchart n (Function.invFunOn Rp S ρ)) =
      φ₀ (uIn,Function.invFunOn (fun V => r₀ (uIn,V)) J ρ)
    rw [hInv,hInv₀]
  let ε₀ := min (min e eF) (min es (min eR (eps1 (uIn/2))))
  have hε₀ : 0 < ε₀ := lt_min (lt_min he heF) (lt_min hes (lt_min heR heHalf))
  let E := Ioo (0:ℝ) ε₀
  have hSelect (ε : E) : ∃ g : ℝ → ℝ,
      let t := uEps ε
      let s := vCurveEps c Λ ε t
      ∃ K : ℝ → ℝ, ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
          (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
        IsDoubleNullSolution 3 Λ (kM uIn t (K V₀)) Ω r φ ∧
        (∀ V ∈ Icc (b0VGamma n t) V₀,
          r (t,K V) = r₀ (t,V) ∧ φ (t,K V) = (1-(ε:ℝ))*φ₀ (t,V)) ∧
        g = coneDatum uIn uIn s r φ ∧
        EqOn g (fun ρ => φ (uIn,Function.invFunOn
          (fun v => 2*r (uIn,v)) (Icc uIn (K V₀)) (2*ρ))) I ∧
        ContDiffOn ℝ 2 g I ∧ ContDiffOn ℝ 2 f₀ I ∧
        (∀ j ≤ 2, ∀ ρ ∈ I, |iteratedDerivWithin j g I ρ -
          iteratedDerivWithin j f₀ I ρ| ≤ C * (ε:ℝ)) ∧
        ∃ Ω' r' φ', IsDevelopment 3 Λ R g (domainOfDependence R) Ω' r' φ' := by
    have hε := ε.2
    have hεw : (ε:ℝ) ∈ Ioo 0 e :=
      ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hεf : (ε:ℝ) ∈ Ioo 0 eF :=
      ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hεr : (ε:ℝ) ∈ Ioo 0 (min eR (eps1 (uIn/2))) :=
      ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    obtain ⟨hat,ht,hw0,hlo,hhi,hw,K,_,_,_,_,hK,d,_,hDom,hTopTrace,_,hSol,hLow,hHigh,_⟩ :=
      hWidths ε hεw
    obtain ⟨hF,hL,hlSol,hCentre,hLS,hTrace,_,_,_⟩ := hLow
    obtain ⟨hχ,_,hP,_,_⟩ := hHigh
    let t := uEps ε
    let s := vCurveEps c Λ ε t
    have heS := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨hts,_,_,hΓ,hNeg⟩ := hSeam uIn hu.2 huS ε hε.1 heS.le hat
    have hVneg : b0Vchart n s < V₀ :=
      (hNeg.trans (b0Vchart_neg (b0vC_neg n hΛ ht))).trans hV.1
    have hKneg : K (b0Vchart n s) = s := by
      have h := hF (show s ∈ Icc uIn s from ⟨(hat.trans hts).le,le_rfl⟩)
      change (if s ≤ t then s else K (b0Vchart n s)) = s at h
      have hBefore : ¬ s ≤ t := hts.not_ge
      exact (ite_eq_right hBefore).symm.trans h
    change IsIncrDiffeoOn 4 _ _ _ (Icc (K (b0Vchart n s)) (K V₀)) at hχ
    rw [hKneg] at hχ
    have hχlo := (congrArg K (hw.leftInvOn ⟨le_rfl,hVneg.le⟩)).trans hKneg
    have hχhi := congrArg K (hw.leftInvOn ⟨hVneg.le,le_rfl⟩)
    change _ = kM uIn t s at hL
    rw [hL] at hlSol hCentre hLS
    obtain ⟨hMargin,hReg,hReg₀,hJets⟩ :=
      hC2 (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) (hPaper 3 (by decide)) hCenter
        ε hεr d.lapse d.radius d.scalar hlSol hCentre hLS hTrace
    have hBgReg : ContDiffOn ℝ 2 f₀ I := hReg₀.congr hBackgroundDatum.symm
    have hBgJets (j : ℕ) (hj : j ≤ 2) (ρ : ℝ) (hρ : ρ ∈ I) :
        |iteratedDerivWithin j (coneDatum uIn uIn s d.radius d.scalar) I ρ -
          iteratedDerivWithin j f₀ I ρ| ≤ C*(ε:ℝ) := by
      rw [← iteratedDerivWithin_congr hBackgroundDatum hρ]
      exact hJets j hj ρ hρ
    have hNative := hDom ▸ hSol
    have hForwardMono := BnChainC.bn12_forward_cone_strictMono hn hu.2 hV.1 ⟨hat.le,ht⟩
      hBG.1 (fun p hp => (B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hBG p hp).2.1)
      (fun p hp => (hExt p hp).2.trans_le (hExt p hp).1)
    obtain ⟨_,ΩF,rF,φF,hForwardDev⟩ := hFullForward ε hεf
    have hR : 0 < R := div_pos (abs_pos.mpr hu.2.ne) (by norm_num)
    have hFullSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p :=
      hDom.symm ▸ (mainNoncollapsingProposition_bondiChartOnFullWidth hat hts
        (hlo.trans hhi) hχ hχlo hχhi hNative hLS (fun p hp => (hP p hp).2.2)).2.1
    have hsX : s ≤ K V₀ := (hχ.mapsTo ⟨hlo.le.trans hhi.le,le_rfl⟩).1.trans
      (hχ.mapsTo ⟨hlo.le.trans hhi.le,le_rfl⟩).2
    have hRays : MapsTo (fun v => (uIn,v)) (Icc uIn (K V₀)) d.domain :=
      fun _ hv => hDom.symm ▸ ⟨le_rfl,hat.le,hv.1,hv.2⟩
    have hRaysSmall := hRays.mono_left (Icc_subset_Icc_right hsX)
    have hZero : d.radius (uIn,uIn) = 0 :=
      (d.centre (uIn,uIn) ⟨hRays ⟨le_rfl,(hat.trans hts).le.trans hsX⟩,rfl⟩).1
    have hRreg := d.solution.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
    have hPreg := d.solution.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    obtain ⟨hMono,_,_,_⟩ := incomingConeBondiJetIdentities ((hat.trans hts).trans_le hsX)
      d.solution.2.1 hRays hRreg hPreg (fun v hv => hFullSlope (uIn,v) (hRays hv))
    obtain ⟨_,hBij,_,_⟩ := incomingConeBondiJetIdentities (hat.trans hts) d.solution.2.1
      hRaysSmall hRreg hPreg (fun v hv => hFullSlope (uIn,v) (hRaysSmall hv))
    simp only [hZero] at hBij
    have hDatum := (bn11_radialDatum_eqOn_of_nestedCones
      (φ := fun v => d.scalar (uIn,v)) hsX hBij hMono).mono (Icc_subset_Icc_right hMargin.le)
    refine ⟨coneDatum uIn uIn s d.radius d.scalar,K,d.lapse,d.radius,d.scalar,hK,hNative,
      (fun V hv => ⟨(hTopTrace V hv).1,(hTopTrace V hv).2.2⟩),rfl,hDatum,hReg,hBgReg,hBgJets,?_⟩
    exact bn12_glueOnRetainedIntegralCone d hat hts hsX hDom hR hMargin hFullSlope hK
      (fun V hv => ⟨(hTopTrace V hv).1,(hTopTrace V hv).2.2⟩) hForwardMono hForwardDev
  choose g hg using hSelect
  let f := fun ε => if h : ε ∈ E then g ⟨ε,h⟩ else 0
  have hReg₀ : ContDiffOn ℝ 2 f₀ I := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hReg₀,_⟩ := hg ⟨ε₀/2,half_pos hε₀,half_lt_self hε₀⟩
    exact hReg₀
  refine ⟨hReg₀,ε₀,hε₀,C,hC,f,?_,?_⟩
  · intro ε hε
    obtain ⟨K,Ω,r,φ,hK,hSol,hTrace,hf,hfDatum,hReg,_,hJets,Ω',r',φ',hDev⟩ := hg ⟨ε,hε⟩
    have hf' : f ε = g ⟨ε,hε⟩ := dite_eq_left hε
    rw [← hf'] at hf hfDatum hReg hJets hDev
    obtain ⟨hMax,hEvery⟩ := BnChainC.bn13_single_of_bn12 hDev
    refine ⟨K,Ω,r,φ,hK,hSol,hTrace,hf,hfDatum,hReg,hJets,⟨Ω',r',φ',hMax⟩,?_⟩
    intro D' O' R' F' hm
    have hDomain := hEvery D' O' R' F' hm
    exact ⟨hDomain,fun hSing => hSing hDomain,
      fun p hp => hm.1.2.2.2.2.2.2.1 p hp,
      fun p hp hc => hm.1.2.2.2.2.2.2.2.1 p hp hc⟩
  · intro τ hτ
    let ε := min (ε₀/2) (τ/(2*C))
    have hε : ε ∈ E :=
      ⟨lt_min (half_pos hε₀) (div_pos hτ (by positivity)),
        (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hJets,_⟩ := hg ⟨ε,hε⟩
    rw [← (show f ε = g ⟨ε,hε⟩ from dite_eq_left hε)] at hJets
    refine ⟨ε,hε,fun j hj ρ hρ => (hJets j hj ρ hρ).trans_lt ?_⟩
    have h := mul_le_mul_of_nonneg_left (min_le_right (ε₀/2) (τ/(2*C))) hC.le
    calc
      C*ε ≤ C*(τ/(2*C)) := h
      _ = τ/2 := by field_simp
      _ < τ := half_lt_self hτ

end CriticalCollapse.NonColl
