module

public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.Prio4.FirstStripAmbientJets
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.CondRIIE1_E.ChartGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set BondiConv2 Elem EpsChainB NCData RrChainC Rrx294

set_option autoImplicit false

/-- The scalar profile on a closed incoming cone has the same radial jets as
the iterated within-domain operator, including the endpoints of the cone. -/
theorem riiE1E_bondiProfile {D : Set (ℝ × ℝ)} {r P : ℝ × ℝ → ℝ}
    {u l b M : ℝ} (hlb : l < b) (hslice : fixedUSlice D u = Icc l b)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D) (hP : ContDiffOn ℝ 3 P D)
    (hRv : ∀ p ∈ D, 0 < partialV D r p)
    (hBound : ∀ v ∈ fixedUSlice D u, ∀ j : ℕ, j ≤ 3 →
      |((RrChainC.radialOperator D r)^[j]) P (u,v)| ≤ M) :
    let incoming := fixedUSlice D u
    let R := fun v => r (u,v)
    let radii := R '' incoming
    let profile := fun ρ => P (u, Function.invFunOn R incoming ρ)
    ContDiffOn ℝ 3 profile radii ∧
      ∀ ρ ∈ radii, ∀ j : ℕ, j ≤ 3 → |iteratedDerivWithin j profile radii ρ| ≤ M := by
  intro incoming R radii profile
  have hSlice : MapsTo (fun v => (u,v)) (Icc l b) D := by
    intro v hv
    change v ∈ fixedUSlice D u
    rwa [hslice]
  have hR : ContDiffOn ℝ 4 R (Icc l b) :=
    hr.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice
  have hSlope (v : ℝ) (hv : v ∈ Icc l b) : 0 < derivWithin R (Icc l b) v := by
    have hDiff : UniqueDiffWithinAt ℝ (fixedUSlice D u) v := by
      rw [hslice]
      exact uniqueDiffOn_Icc hlb v hv
    have heq := derivWithin_fixedUSlice_eq_partialV (p := (u,v))
      hDiff (hr.differentiableOn (by norm_num) _ (hSlice hv))
    rw [hslice] at heq
    exact heq.symm ▸ hRv _ (hSlice hv)
  obtain ⟨_,hImage,hInvMap,_,_,hInv⟩ := P66ExtB.radialChart_interval hlb hR hSlope
  have hPTrace : ContDiffOn ℝ 3 (fun v => P (u,v)) (Icc l b) :=
    hP.comp (contDiffOn_const.prodMk contDiffOn_id) hSlice
  have hReg := hPTrace.comp (hInv.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hInvMap
  have hJets := RiiEps.radialSliceData_iterated_radial hlb hslice hD hr hP hRv
  have hOperators : RrChainC.radialOperator D r = BdBondi.radial D r := by
    funext f p
    simp only [RrChainC.radialOperator,BdBondi.radial,div_eq_mul_inv,mul_comm]
  have hIncoming : incoming = Icc l b := hslice
  refine ⟨?_,?_⟩
  · simpa only [profile,radii,hIncoming,hImage,Function.comp_def] using hReg
  · rintro ρ ⟨v,hv,rfl⟩ j hj
    have hv' : v ∈ Icc l b := hIncoming ▸ hv
    have hb := hBound v hv j hj
    rw [hOperators] at hb
    simpa only [profile,radii,hIncoming,RiiEps.radialSliceData,Function.comp_def] using
      (hJets j hj v hv').symm ▸ hb

/-- The incoming section of the first-strip power chart is a genuine closed
interval, even when one of the corrected chart sides degenerates. -/
theorem riiE1E_incomingPowerSlice {c Λ uIn eps : ℝ} (hΛ : Λ < 0)
    (hε : 0 < eps) (hu : uIn < uEps eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) :
    let b := 1-(cEps c eps)^2
    let S := firstStrip c Λ uIn eps
    let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' S
    let a := negativePowerChart b (vCurveEps c Λ eps uIn)
    let e := negativePowerChart b (epsilonSeam c Λ eps)
    a < e ∧ fixedUSlice T uIn = Icc a e := by
  intro b S T a e
  let l := vCurveEps c Λ eps uIn
  let r := epsilonSeam c Λ eps
  let t := uEps eps
  have ht : t < 0 := uEps_neg hε
  have hr : r < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hlr : l < r :=
    (rr64bW_curveStrictMono hΛ hd) (hu.trans ht).le ht.le hu
  have hmono := (negativePowerChart_diffeomorphism (sub_pos.mpr ha) 1).strictMonoOn
  have hl : l < 0 := hlr.trans hr
  have hcont := (negativePowerChart_contDiffOn b 1).continuousOn
  have hNeg : Icc l r ⊆ Iio (0:ℝ) := fun _ hv => hv.2.trans_lt hr
  have hImage : negativePowerChart b '' Icc l r = Icc a e :=
    (hcont.mono hNeg).image_Icc_of_monotoneOn hlr.le (hmono.mono hNeg).monotoneOn
  refine ⟨hmono hl hr hlr,?_⟩
  rw [← hImage]
  ext v
  constructor
  · rintro ⟨p,hp,heq⟩
    have hpU : p.1 = uIn := congrArg Prod.fst heq
    exact ⟨p.2,⟨by simpa only [l,hpU] using hp.1.2.2.1,hp.2⟩,congrArg Prod.snd heq⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(uIn,w),⟨⟨le_rfl,hu.le,hw.1,(hw.2.trans hr.le)⟩,hw.2⟩,rfl⟩

/-- Every time strictly below the terminal time has a nondegenerate closed
power-chart section. -/
theorem riiE1E_powerSliceAt {c Λ uIn eps u : ℝ} (hΛ : Λ < 0)
    (hε : 0 < eps) (hu : u ∈ Ico uIn (uEps eps)) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) :
    let b := 1-(cEps c eps)^2
    let S := firstStrip c Λ uIn eps
    let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' S
    let a := negativePowerChart b (vCurveEps c Λ eps u)
    let e := negativePowerChart b (epsilonSeam c Λ eps)
    a < e ∧ fixedUSlice T u = Icc a e := by
  intro b S T a e
  let l := vCurveEps c Λ eps u
  let r := epsilonSeam c Λ eps
  let t := uEps eps
  have ht : t < 0 := uEps_neg hε
  have hr : r < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hlr : l < r :=
    (rr64bW_curveStrictMono hΛ hd) (hu.2.trans ht).le ht.le hu.2
  have hmono := (negativePowerChart_diffeomorphism (sub_pos.mpr ha) 1).strictMonoOn
  have hl : l < 0 := hlr.trans hr
  have hcont := (negativePowerChart_contDiffOn b 1).continuousOn
  have hNeg : Icc l r ⊆ Iio (0:ℝ) := fun _ hv => hv.2.trans_lt hr
  have hImage : negativePowerChart b '' Icc l r = Icc a e :=
    (hcont.mono hNeg).image_Icc_of_monotoneOn hlr.le (hmono.mono hNeg).monotoneOn
  refine ⟨hmono hl hr hlr,?_⟩
  rw [← hImage]
  ext v
  constructor
  · rintro ⟨p,hp,heq⟩
    have hpU : p.1 = u := congrArg Prod.fst heq
    exact ⟨p.2,⟨by simpa only [l,hpU] using hp.1.2.2.1,hp.2⟩,congrArg Prod.snd heq⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(u,w),⟨⟨hu.1,hu.2.le,hw.1,(hw.2.trans hr.le)⟩,hw.2⟩,rfl⟩

/-- Transfer a scalar radial estimate through the closed-side RR-F1-S1
identity. Restriction on the power side keeps the full-strip radial
iterations at each point of that side. -/
theorem riiE1E_bondiScalarSideTransfer
    {T Tside Dside : Set (ℝ × ℝ)} {R P rHat pHat : ℝ × ℝ → ℝ}
    {Fhat : ℝ × ℝ → ℝ × ℝ} {weight : ℕ → ℝ × ℝ → ℝ}
    (hSub : Tside ⊆ T) (hDiff : UniqueDiffOn ℝ T) (hDiffSide : UniqueDiffOn ℝ Tside)
    (hR : ContDiffOn ℝ 4 R T) (hP : ContDiffOn ℝ 3 P T)
    (hRv : ∀ p ∈ T, 0 < partialV T R p)
    (hCov : ∀ q ∈ Tside, ∀ j : ℕ, j ≤ 3 →
      ((radialOperator Tside R)^[j]) P q =
        ((radialOperator Dside rHat)^[j]) pHat (Fhat q))
    (hBound : ∀ q ∈ Tside, ∀ j : ℕ, j ≤ 3 →
      |((radialOperator Dside rHat)^[j]) pHat (Fhat q)| ≤ weight j q) :
    ∀ q ∈ Tside, ∀ j : ℕ, j ≤ 3 →
      |((radialOperator T R)^[j]) P q| ≤ weight j q := by
  have eqOps (S : Set (ℝ × ℝ)) : radialOperator S R = BdBondi.radial S R := by
    funext f p
    simp only [radialOperator,BdBondi.radial,div_eq_mul_inv,mul_comm]
  intro q hq j hj
  have hjR : ((0+j+1 : ℕ) : WithTop ℕ∞) ≤ 4 := by
    exact_mod_cast (show 0+j+1 ≤ 4 by omega)
  have hjP : ((0+j : ℕ) : WithTop ℕ∞) ≤ 3 := by
    exact_mod_cast (show 0+j ≤ 3 by omega)
  have hRestrict :=
    (Prio4.firstStrip_radialIterate_restrict hDiffSide hDiff hSub j 0
      (hR.of_le hjR) (hP.of_le hjP) (fun p hp => (hRv p hp).ne')).2 hq
  rw [← eqOps Tside, ← eqOps T] at hRestrict
  rw [← hRestrict,hCov q hq j hj]
  exact hBound q hq j hj

/-- The bound on the incoming cone can be fixed before epsilon whenever the
outgoing absolute label is at most one. -/
theorem riiE1E_incomingUniform {u C B : ℝ} (hu : u < 0) (hu₁ : |u| ≤ 1)
    (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ C_in > 0, ∀ {D : Set (ℝ × ℝ)} {r P : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℝ},
      (∀ q ∈ D, q.1 = u → 0 ≤ W q ∧ W q ≤ 1) →
      (∀ q ∈ D, q.1 = u → |P q| ≤ B) →
      (∀ q ∈ D, q.1 = u → ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((radialOperator D r)^[j]) P q| ≤
          C*(|q.1|^(-(j:ℝ))+W q^(1/2:ℝ)*|q.1|^(-20:ℝ))) →
      ∀ q ∈ D, q.1 = u → ∀ j : ℕ, j ≤ 3 → |((radialOperator D r)^[j]) P q| ≤ C_in := by
  let C_in := B+C*(|u|^(-3:ℝ)+|u|^(-20:ℝ))
  have hu₀ : 0 < |u| := abs_pos.mpr hu.ne
  refine ⟨C_in,by dsimp only [C_in]; positivity,?_⟩
  intro D r P W hW hVal hJets q hq hqu j hj
  cases j with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact (hVal q hq hqu).trans (le_add_of_nonneg_right (by positivity))
  | succ j =>
    have h := hJets q hq hqu (j+1) (by omega) hj
    rw [hqu] at h
    have hLead := Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁
      (show (-3:ℝ) ≤ -((j+1:ℕ):ℝ) by exact_mod_cast (show (-3:ℤ) ≤ -(↑(j+1):ℤ) by omega))
    obtain ⟨hW₀,hW₁⟩ := hW q hq hqu
    have hError := mul_le_of_le_one_left (by positivity : 0 ≤ |u|^(-20:ℝ))
      (Real.rpow_le_one hW₀ hW₁ (by norm_num : 0 ≤ (1/2:ℝ)))
    exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add hLead hError) hC.le).trans
      (le_add_of_nonneg_left hB))

end CriticalCollapse.Cond
