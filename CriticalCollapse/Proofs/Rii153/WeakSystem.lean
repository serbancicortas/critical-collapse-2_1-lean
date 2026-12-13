module

public import CriticalCollapse.Proofs.Rii153.WeakLeibniz
public import CriticalCollapse.Proofs.Rii153.RegionGeometry

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory Filter Topology RiiX2

/-- The comparison class in RII-MAIN-GAPS §3(iii), arXiv v1 L.1395–1416:
xi is C¹; T and its horizontal derivative TU are continuous. Horizontal
derivatives are within the actual closed source slices, including endpoints.
No v derivative or full C¹ regularity of T is assumed. -/
structure WeakApproximateSystem (a Λ c : ℝ) where
  xi : ℝ × ℝ → ℝ
  T : ℝ × ℝ → ℝ
  TU : ℝ × ℝ → ℝ
  xi_regular : ContDiffOn ℝ 1 xi (XiOde.regionII a (XiOde.paperCurve Λ c))
  xi_positive : ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c), 0 < xi p
  T_continuous : ContinuousOn T (XiOde.regionII a (XiOde.paperCurve Λ c))
  TU_continuous : ContinuousOn TU (XiOde.regionII a (XiOde.paperCurve Λ c))
  u_derivative : ∀ y < 0, ∀ t ∈ Icc a (curveU |Λ| (c ^ 2) y),
    HasDerivWithinAt (fun s => T (s,y)) (TU (t,y)) (Icc a (curveU |Λ| (c ^ 2) y)) t
  v_equation : ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
    partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (fun p => Real.log (xi p)) p = T p
  u_equation : ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
    TU p = Λ / 4 * p.1 * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 *
      partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) xi p
  xi_C : ∀ t ∈ Ico a 0, xi (t,XiOde.paperCurve Λ c t) = 1
  T_C : ∀ t ∈ Ico a 0, T (t,XiOde.paperCurve Λ c t) =
    (c ^ 2 + regionAlpha (c ^ 2)) / (|t| * derivWithin (XiOde.paperCurve Λ c) (Iio 0) t)

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), arXiv v1 L.1419–1428):
the approximate xi ODE in the exact weaker comparison class on a
compact parameter interval lying below the target v. -/
theorem weakXiOde_local {a Λ c l b x v : ℝ} (hΛ : Λ < 0)
    (S : WeakApproximateSystem a Λ c) (hal : a ≤ l) (hlb : l < b) (hb : b < 0)
    (hx : x ∈ Ioo l b) (hv : v < 0) (hwidth : XiOde.paperCurve Λ c b < v) :
    HasDerivAt (fun s => S.xi (s,v))
      (|x|⁻¹ * S.xi (x,v) * ((S.xi (x,v) - 1) * |x| ^ (2 - regionAlpha (c ^ 2)) -
        c ^ 2 - regionAlpha (c ^ 2))) x := by
  let pc := XiOde.paperCurve Λ c
  let D := XiOde.regionII a pc
  have hK : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hm : MonotoneOn pc (Iio 0) := XiOde.sourceCurve_monotone hK
  have hD : UniqueDiffOn ℝ D := (sourceRegionII_calculus a Λ c hΛ).1
  have hseg : ∀ s ∈ Icc l b, ∀ y ∈ Icc (pc s) v, (s,y) ∈ D := by
    intro s hs y hy
    exact ⟨⟨hal.trans hs.1,hs.2.trans_lt hb⟩,hy.1,hy.2.trans_lt hv⟩
  have hw : ∀ s ∈ Icc l b, pc s ≤ v :=
    fun s hs => (hm (hs.2.trans_lt hb) hb hs.2).trans hwidth.le
  have hex : ∀ s ∈ Icc l b, S.xi (s,v) = Real.exp (∫ y in pc s..v, S.T (s,y)) := by
    intro s hs
    exact XiOde.exp_integral_of_dvLog (hw s hs) hD S.xi_regular S.xi_positive S.v_equation
      (hseg s hs) (S.xi_C s ⟨hal.trans hs.1,hs.2.trans_lt hb⟩)
  have hi := weak_movingLower hΛ hal hlb hb ⟨hx.1.le,hx.2.le⟩ hv hwidth
    S.T_continuous S.TU_continuous S.u_derivative
  have hxI : x ∈ Icc l b := ⟨hx.1.le,hx.2.le⟩
  have hd := (hi.exp.congr_of_mem hex hxI).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rw [← hex x hxI] at hd
  have hTU : (∫ y in pc x..v, S.TU (x,y)) =
      (Λ / 4 * x * curveGamma |Λ| (regionAlpha (c ^ 2)) x) * (S.xi (x,v)-1) := by
    calc
      _ = ∫ y in pc x..v, (Λ / 4 * x * curveGamma |Λ| (regionAlpha (c ^ 2)) x) *
          partialV D S.xi (x,y) := by
        exact intervalIntegral.integral_congr (fun y hy =>
          S.u_equation (x,y) (hseg x hxI y (by simpa [uIcc_of_le (hw x hxI)] using hy)))
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,XiOde.integrate_partialV (hw x hxI) hD S.xi_regular
          (hseg x hxI),S.xi_C x ⟨hal.trans hx.1.le,hx.2.trans hb⟩]
  have hpcn : derivWithin pc (Iio 0) x ≠ 0 := by
    rw [derivWithin_of_isOpen isOpen_Iio (hx.2.trans hb)]
    exact (XiOde.sourceCurve_deriv_pos hK (hx.2.trans hb)).ne'
  have hint : HasDerivAt (fun s => S.xi (s,v))
      (S.xi (x,v) * (-derivWithin pc (Iio 0) x * S.T (x,pc x) +
        Λ / 4 * x * curveGamma |Λ| (regionAlpha (c ^ 2)) x * (S.xi (x,v)-1))) x := by
    convert hd using 1
    rw [hTU]
    ring
  exact XiOde.approxXiOde_of_integrated_system (hx.2.trans hb) hΛ hpcn rfl
    (S.T_C x ⟨hal.trans hx.1.le,hx.2.trans hb⟩) rfl hint

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), arXiv v1 L.1426):
the xi ODE holds on the full source region in the exact comparison class,
including its edges, by continuity of the within-domain xi derivative. -/
theorem weakXiOde {a Λ c : ℝ} (hΛ : Λ < 0) (S : WeakApproximateSystem a Λ c) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) S.xi p =
        |p.1|⁻¹ * S.xi p * ((S.xi p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) -
          c ^ 2 - regionAlpha (c ^ 2)) := by
  let pc := XiOde.paperCurve Λ c
  let D := XiOde.regionII a pc
  have hK : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hpcCont : Continuous pc :=
    continuous_const.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_id.neg)
  obtain ⟨hD,hcl⟩ := sourceRegionII_calculus a Λ c hΛ
  have hpart : ContinuousOn (partialU D S.xi) D :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using S.xi_regular) hD).continuousOn
  have ha : ContinuousOn (fun p : ℝ × ℝ => |p.1|) D := (continuous_abs.comp continuous_fst).continuousOn
  have hn : ∀ p ∈ D, |p.1| ≠ 0 := fun p hp => abs_ne_zero.mpr hp.1.2.ne
  have hR : ContinuousOn (fun p => |p.1|⁻¹ * S.xi p *
      ((S.xi p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) - c ^ 2 - regionAlpha (c ^ 2))) D :=
    ((ha.inv₀ hn).mul S.xi_regular.continuousOn).mul
      ((((S.xi_regular.continuousOn.sub continuousOn_const).mul
        (ha.rpow_const (fun p hp => Or.inl (hn p hp)))).sub continuousOn_const).sub continuousOn_const)
  have he : EqOn (partialU D S.xi) (fun p => |p.1|⁻¹ * S.xi p *
      ((S.xi p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) - c ^ 2 - regionAlpha (c ^ 2))) (interior D) := by
    intro p hp
    have hpD : p ∈ D := interior_subset hp
    have hnhds : D ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hleft : (p.1-r/2,p.2) ∈ D := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · rw [Real.dist_eq,show p.1-r/2-p.1 = -(r/2) by ring,abs_neg,abs_of_pos (half_pos hr)]
        linarith
      · simpa only [dist_self] using hr
    have hdown : (p.1,p.2-r/2) ∈ D := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · simpa only [dist_self] using hr
      · rw [Real.dist_eq,show p.2-r/2-p.2 = -(r/2) by ring,abs_neg,abs_of_pos (half_pos hr)]
        linarith
    have hax : a < p.1 := by linarith [hleft.1.1]
    have hpxv : pc p.1 < p.2 := by linarith [hdown.2.1]
    have hn0 : ∀ᶠ t in 𝓝 p.1, t < 0 := Iio_mem_nhds hpD.1.2
    have hnear : ∀ᶠ t in 𝓝 p.1, t < 0 ∧ pc t < p.2 :=
      hn0.and (hpcCont.continuousAt.eventually (Iio_mem_nhds hpxv))
    obtain ⟨e,hepos,heball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    let b := p.1+e/2
    let l := (a+p.1)/2
    have hbe : b ∈ Metric.ball p.1 e := by
      rw [Metric.mem_ball,Real.dist_eq]
      dsimp [b]
      rw [add_sub_cancel_left,abs_of_pos (half_pos hepos)]
      linarith
    have hb : b < 0 := (heball b hbe).1
    have hwidth : pc b < p.2 := (heball b hbe).2
    have hl : a ≤ l := by dsimp [l]; linarith
    have hxl : l < p.1 := by dsimp [l]; linarith
    have hxb : p.1 < b := by dsimp [b]; linarith
    have hd := weakXiOde_local hΛ S hl (hxl.trans hxb) hb ⟨hxl,hxb⟩ hpD.2.2 hwidth
    have hfull := ((S.xi_regular.differentiableOn (by norm_num)) p hpD).hasFDerivWithinAt.hasFDerivAt hnhds
    have hline := hfull.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hline' : HasDerivAt (fun t => S.xi (t,p.2)) (partialU D S.xi p) p.1 := by
      simpa only [Function.comp_def,partialU,Prod.mk.eta,id_eq] using! hline
    exact hline'.unique hd
  exact he.of_subset_closure hpart hR interior_subset hcl

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), source L.1374–1378):
uniqueness of gamma in the exact comparison class T,T_u continuous;
no v differentiability of the second unknown is assumed. -/
theorem riiGa_weakUniqueness {a Λ c : ℝ} (hΛ : Λ < 0)
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (S : WeakApproximateSystem a Λ c) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      S.xi p * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 = gammaA |Λ| (c ^ 2) p := by
  intro p hp
  have hs : curveU |Λ| (c ^ 2) p.2 < 0 := curveU_neg (abs_pos.mpr hΛ.ne) hp.2.2
  have hps := (paperCurve_le_iff hΛ hp.1.2 hp.2.2).1 hp.2.1
  have ha := hp.1.1.trans hps
  let I := Icc a (curveU |Λ| (c ^ 2) p.2)
  have hm : MapsTo (fun t => (t,p.2)) I (XiOde.regionII a (XiOde.paperCurve Λ c)) := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    exact ⟨⟨ht.1,ht0⟩,(paperCurve_le_iff hΛ ht0 hp.2.2).2 ht.2,hp.2.2⟩
  have hf : ContDiffOn ℝ 1 (fun t => S.xi (t,p.2)) I :=
    S.xi_regular.comp (contDiffOn_id.prodMk contDiffOn_const) hm
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun t => S.xi (t,p.2))
      (|t|⁻¹ * S.xi (t,p.2) * ((S.xi (t,p.2) - 1) * |t| ^ (2 - regionAlpha (c ^ 2)) -
        c ^ 2 - regionAlpha (c ^ 2))) I t := by
    intro t ht
    have h := ((S.xi_regular.differentiableOn (by norm_num)) (t,p.2) (hm ht)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I p.2)) hm
    have h' : HasDerivWithinAt (fun s => S.xi (s,p.2))
        (partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) S.xi (t,p.2)) I t := by
      simpa only [Function.comp_def,partialU,Prod.mk.eta,id_eq] using! h
    exact h'.congr_deriv (weakXiOde hΛ S (t,p.2) (hm ht))
  have hi := energyCurve_inverse (curveK_pos (q := c ^ 2) (abs_pos.mpr hΛ.ne))
    (show 0 < c ^ 2 + 2 by positivity) hp.2.2.le
  have hi' : XiOde.paperCurve Λ c (curveU |Λ| (c ^ 2) p.2) = p.2 := by
    simpa only [XiOde.paperCurve,XiOde.sourceCurve,energyCurve,energyInverse,curveU,
      curveK,abs_of_neg hp.2.2] using hi
  have hC := S.xi_C _ ⟨ha,hs⟩
  rw [hi'] at hC
  exact riiGa_uniqueSlice hΛ hc hc1 hp.2.2 ha hf hd hC p.1 ⟨hp.1.1,hps⟩

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), source L.1378):
the second unknown is also unique in the exact weaker comparison class. -/
theorem riiGa_weakThetaUniqueness {a Λ c : ℝ} (hΛ : Λ < 0)
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (S : WeakApproximateSystem a Λ c) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      S.T p = partialV (XiOde.regionII a (XiOde.paperCurve Λ c))
        (fun p => Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1)) p := by
  have he : EqOn (fun p => Real.log (S.xi p))
      (fun p => Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1))
      (XiOde.regionII a (XiOde.paperCurve Λ c)) := by
    intro p hp
    change Real.log (S.xi p) = Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1)
    have hΓ : curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 ≠ 0 := by
      dsimp [curveGamma]
      exact mul_ne_zero (div_ne_zero (by norm_num) (abs_ne_zero.mpr hΛ.ne))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.2.ne) _).ne'
    rw [← riiGa_weakUniqueness hΛ hc hc1 S p hp,mul_div_cancel_right₀ _ hΓ]
  intro p hp
  rw [← S.v_equation p hp]
  exact DoubleNull.partialV_congr he hp

end CriticalCollapse.Rii153
