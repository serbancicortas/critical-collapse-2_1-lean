module

public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter B0 CentreExt DoubleNull Geom LocRi191 NCData RiiX2 RrChainA RrChainC
open scoped Topology

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). The first strip is the outgoing image of a centre
triangle under the prescribed increasing matching curve. -/
private theorem physicalFirstStripUniqueDiff {a t c Λ ε : ℝ}
    (hat : a < t) (ht : t < 0) (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) :
    UniqueDiffOn ℝ {p : ℝ × ℝ | p.1 ∈ Icc a t ∧
      p.2 ∈ Icc (vCurveEps c Λ ε p.1) (vCurveEps c Λ ε t)} := by
  let g := vCurveEps c Λ ε
  let C := curveCoeffEps c Λ ε
  let q := (cEps c ε)^2+2
  let T := centreTriangle a t
  let F := fun p : ℝ × ℝ => (p.1,g p.2)
  have hC : 0 < C := rrP_curveCoefficient_pos hΛ
  have hq : 0 < q := by dsimp [q]; positivity
  have hd (v : ℝ) (hv : v < 0) :
      HasDerivAt g (C*(q*(-v)^(q-1))) v := by
    have h := ((((hasDerivAt_id v).neg).rpow_const (p := q)
      (Or.inl (neg_ne_zero.mpr hv.ne))).const_mul (-C))
    have h' : HasDerivAt (fun v : ℝ => -C*(-v)^q) (C*(q*(-v)^(q-1))) v := by
      convert h using 1 <;> simp
    apply h'.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hv] with x hx
    change vCurveEps c Λ ε x = -C*(-x)^q
    rw [rrP_curveFormula hc,abs_of_neg hx,neg_mul]
  have hg := (rr64bW_curveStrictMono hΛ hc).monotoneOn
  have hImage : F '' T = {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ p.2 ∈ Icc (g p.1) (g t)} := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨hz.1,hz.2.1.trans hz.2.2⟩,
        hg (hz.2.1.trans (hz.2.2.trans ht.le)) (hz.2.2.trans ht.le) hz.2.1,
        hg (hz.2.2.trans ht.le) ht.le hz.2.2⟩
    · intro hp
      have hcont : ContinuousOn g (Icc p.1 t) :=
        fun x hx => (hd x (hx.2.trans_lt ht)).continuousAt.continuousWithinAt
      obtain ⟨v,hv,he⟩ := (hcont.image_Icc_of_monotoneOn hp.1.2
        (hg.mono fun _ hx => hx.2.trans ht.le)) ▸ hp.2
      exact ⟨(p.1,v),⟨hp.1.1,hv.1,hv.2⟩,Prod.ext rfl he⟩
  rw [← hImage]
  apply (uniqueDiffOn_centreTriangle hat).image
    (f' := fun p => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((C*(q*(-p.2)^(q-1))) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  · intro p hp
    exact (hasFDerivAt_fst.prodMk
      ((hd p.2 (hp.2.2.trans_lt ht)).comp_hasFDerivAt p hasFDerivAt_snd)).hasFDerivWithinAt
  · intro p hp
    have hc' : 0 < C*(q*(-p.2)^(q-1)) :=
      mul_pos hC (mul_pos hq (Real.rpow_pos_of_pos (neg_pos.mpr (hp.2.2.trans_lt ht)) _))
    apply Function.Surjective.denseRange
    intro y
    refine ⟨(y.1,y.2/(C*(q*(-p.2)^(q-1)))),Prod.ext rfl ?_⟩
    change (C*(q*(-p.2)^(q-1))) * (y.2/(C*(q*(-p.2)^(q-1)))) = y.2
    exact mul_div_cancel₀ _ hc'.ne'

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). A covered mixed solution restricts to the physical
Region I and first-strip union. In the real-power coordinate the first
strip uses the same scalar and radius and the exact inverse lapse Jacobian.
All derivatives are taken on the corresponding closed domains. -/
theorem mainNoncollapsingProposition_physicalLowerCharts
    {a t c Λ ε : ℝ} (hat : a < t) (ht : t < 0) (hΛ : Λ < 0)
    (hc : cEps c ε ≠ 0) (hsubcrit : (cEps c ε)^2 < 1)
    (hSmall : |a| < (curveCoeffEps c Λ ε)^(-(1/((cEps c ε)^2+1))))
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hCentre : HasCenterData D (phiCenterLog (cEps c ε)) Ω r φ)
    (hCover : kM a t (vCurveEps c Λ ε t) ⊆ D)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) :
    let S := {p : ℝ × ℝ | p.1 ∈ Icc a t ∧
      p.2 ∈ Icc (vCurveEps c Λ ε p.1) (vCurveEps c Λ ε t)}
    let D₁ := regionIEps a t c Λ ε ∪ S
    let m := 1/(2*(1-(cEps c ε)^2))
    let P := l94VChart m
    let Pi := inverseVChart m
    let T := (fun p : ℝ × ℝ => (p.1,P p.2)) '' S
    let ΩV := fun p : ℝ × ℝ => Ω (p.1,Pi p.2) * derivWithin Pi (Iio 0) p.2
    let rV := fun p : ℝ × ℝ => r (p.1,Pi p.2)
    let φV := fun p : ℝ × ℝ => φ (p.1,Pi p.2)
    D₁ = kM a t (vCurveEps c Λ ε t) ∧
    IsDoubleNullSolution 3 Λ D₁ Ω r φ ∧ HasCenterData D₁ (phiCenterLog (cEps c ε)) Ω r φ ∧
    (∀ p ∈ D₁, 0 < partialV D₁ r p) ∧
    IsDoubleNullSolution 3 Λ T ΩV rV φV ∧
    (∀ p ∈ S, ΩV (p.1,P p.2) = 2*m*|P p.2|^(2*m-1)*Ω p ∧
      rV (p.1,P p.2) = r p ∧ φV (p.1,P p.2) = φ p) ∧
    ∀ p ∈ T, 0 < rV p ∧ 0 < partialV T rV p := by
  intro S D₁ m P Pi T ΩV rV φV
  let g := vCurveEps c Λ ε
  have hcurve := vCurveEps_gt_u_onInterval hΛ hc (hat.trans ht) ht hSmall
  have htop := hcurve t ⟨hat.le,le_rfl⟩
  have htopNeg := vCurveEps_neg c Λ ε t hΛ hc ht
  have hneg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.2.trans_lt htopNeg
  have hmono := (rr64bW_curveStrictMono hΛ hc).monotoneOn
  have hDom : D₁ = kM a t (g t) := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans
          (hmono (hp.2.1.trans ht.le) ht.le hp.2.1)⟩
      · exact ⟨hp.1.1,hp.1.2,(hcurve p.1 hp.1).le.trans hp.2.1,hp.2.2⟩
    · intro hp
      rcases le_total p.2 (g p.1) with h | h
      · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
      · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,h,hp.2.2.2⟩
  have hLower : D₁ ⊆ D := hDom.symm ▸ hCover
  have hDU : UniqueDiffOn ℝ D₁ := hDom.symm ▸ gtContU_uniqueDiff_kM hat htop
  have hSU : UniqueDiffOn ℝ S := physicalFirstStripUniqueDiff hat ht hΛ hc
  have hS : S ⊆ D := subset_union_right.trans hLower
  have hR (p : ℝ × ℝ) (hp : p ∈ D) :=
    hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hm : 0 < m := one_div_pos.mpr (by linarith)
  have hCov := l94Audit_realChartCovariance (Λ := Λ) hm 3 hneg Ω r φ
  have hStrip := Model2.isDoubleNullSolution_mono hsol hS hSU
  have hPow := l94Audit_realChartDiffeomorphism hm 4
  refine ⟨hDom,Model2.isDoubleNullSolution_mono hsol hLower hDU,
    hasCenterData_restrict (gtContU_solution_two hsol) hCentre hLower hDU,?_,
    hCov.1.mpr hStrip,?_,?_⟩
  · intro p hp
    rw [Model2.partialV_subset hLower hDU hp (hR p (hLower hp))]
    exact hSlope p (hLower hp)
  · intro p hp
    have hV := hPow.mapsTo (hneg p hp)
    have hInv : Pi (P p.2) = p.2 := hPow.leftInvOn (hneg p hp)
    dsimp [ΩV,rV,φV]
    rw [hInv,(l94Audit_inverseJacobian hm hV).1,mul_comm (Ω p)]
    exact ⟨rfl,rfl,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hInv : Pi (P p.2) = p.2 := hPow.leftInvOn (hneg p hp)
    have hOff : p ∉ centerLine := ((hcurve p.1 hp.1).trans_le hp.2.1).ne
    have hsign := (hCov.2 hStrip p hp).2
    rw [Model2.partialV_subset hS hSU hp (hR p (hS hp)),
      sign_eq_one_iff.mpr (hSlope p (hS hp))] at hsign
    have hpos : 0 < r p :=
      lt_of_le_of_ne (hCentre.1 p (hS hp)).1
        (Ne.symm fun h => hOff ((hCentre.1 p (hS hp)).2.mp h))
    exact ⟨by simpa only [rV,hInv,Prod.eta] using hpos,sign_eq_one_iff.mp hsign⟩

end CriticalCollapse.NonColl
