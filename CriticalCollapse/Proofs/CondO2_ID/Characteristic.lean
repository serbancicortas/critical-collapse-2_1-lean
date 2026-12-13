module

public import CriticalCollapse.Proofs.CondO2_ID.Trace
public import CriticalCollapse.Proofs.CondO2_ID.Representation
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull O2Chain NCData Geom

set_option autoImplicit false

/-- Backward closure of the first-strip bootstrap set includes the entire
characteristic region of each of its points. -/
theorem o2Id_characteristicRegion_subset_firstStripPast {c Λ uIn ε : ℝ}
    {S' : Set (ℝ × ℝ)} (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    (hpast : IsBPast (RrChainC.firstStrip c Λ uIn ε) S') {p : ℝ × ℝ} (hp : p ∈ S') :
    characteristicRegion (cEps c ε) Λ p.1 p.2 ⊆ S' := by
  have hpS := hpast.1 hp
  have ht := Elem.uEps_neg hε
  have hvEq := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε)
  have hd' : cEps c ε ≠ 0 := fun h => by simp [h] at hd
  have htop : p.2 ≤ vCurve (cEps c ε) Λ (Elem.uEps ε) := (hvEq _) ▸ hpS.2
  have hv := htop.trans_lt (Riixi300.xi_vCurve_neg_of_neg hd' hΛ ht)
  let b := uCurve (cEps c ε) Λ p.2
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hd' hΛ hv
  have hbt : b ≤ Elem.uEps ε := by
    apply (o2Mj_curveMonotone hd hΛ).le_iff_le hb.le ht.le |>.mp
    rwa [Riid288.vCurve_uCurve hd hΛ hv]
  intro z hz
  have hzS : z ∈ RrChainC.firstStrip c Λ uIn ε :=
    ⟨⟨hpS.1.1.trans hz.1, hz.2.1.trans hbt, (hvEq z.1).symm ▸ hz.2.2.1,
      hz.2.2.2.trans hv.le⟩, hz.2.2.2.trans hpS.2⟩
  exact hpast.2 p hp z hzS ⟨hz.1, hz.2.2.2⟩

private theorem o2Id_logRadius_additive {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    {Λ a b v : ℝ} (hSol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hΛ : Λ < 0) (hab : a ≤ b)
    (hline : ∀ t ∈ Icc a b, (t, v) ∈ D)
    (hR : ∀ t ∈ Icc a b, 0 < partialV D R (t, v)) :
    Real.log (partialV D R (a, v)) = Real.log (partialV D R (b, v)) +
      ∫ t in a..b, |Λ| / 2 * Model2.renormLapse D O R (t, v) * R (t, v) := by
  let γ := Model2.renormLapse D O R
  let F := fun t => Real.log (partialV D R (t, v))
  have hRV : ContDiffOn ℝ 2 (partialV D R) D :=
    contDiffOn_partialV hSol.2.2.2.1 hSol.2.1
  have hTrace : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hγ : ContinuousOn (fun t => γ (t, v)) (Icc a b) :=
    (hSol.2.2.1.continuousOn.comp hTrace hline).div
      (hRV.continuousOn.comp hTrace hline) (fun t ht => (hR t ht).ne')
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt F (Λ / 2 * γ (t, v) * R (t, v)) (Icc a b) t := by
    have h := (hRV.differentiableOn (by norm_num) (t, v) (hline t ht)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t
        ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)) hline
    have hlog := h.log (hR t ht).ne'
    change HasDerivWithinAt F (partialU D (partialV D R) (t, v) / partialV D R (t, v))
      (Icc a b) t at hlog
    have hw := ((Model2.pDoubleNullSystem_iff.mp hSol).2.2.2.2.2.2 (t, v) (hline t ht)).2.1
    apply hlog.congr_deriv
    dsimp [γ, Model2.renormLapse]
    field_simp [(hR t ht).ne']
    linarith only [hw]
  have hint : IntervalIntegrable (fun t => Λ / 2 * γ (t, v) * R (t, v)) volume a b :=
    ((hγ.const_mul _).mul (hSol.2.2.2.1.continuousOn.comp hTrace hline)).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  have hsign : (∫ t in a..b, |Λ| / 2 * γ (t, v) * R (t, v)) =
      -(∫ t in a..b, Λ / 2 * γ (t, v) * R (t, v)) := by
    simp only [abs_of_neg hΛ, neg_div, neg_mul, intervalIntegral.integral_neg]
  rw [hsign, hFTC]
  dsimp [F]
  ring

/-- Exact lapse and outgoing-radius representations on a closed characteristic.
The solution equations are used on the characteristic region and the
integrating factor is differentiated along its horizontal interval. -/
theorem o2Id_characteristicRepresentation {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    {c d Λ a v : ℝ} (hSol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (hsub : characteristicRegion c Λ a v ⊆ D)
    (hR : ∀ p ∈ characteristicRegion c Λ a v, 0 < partialV D R p) :
    let b := uCurve c Λ v
    let k := d ^ 2 * (c ^ 2 + 2)
    let γ := Model2.renormLapse D O R
    let γC := fun s => γ (s, vCurve c Λ s)
    let ξ := fun s => γ (s, v) / γC s
    let q := fun s => |Λ| / 4 * |s| * γC s
    let I := fun s => printedIPrime D O R Φ d c Λ (s, v)
    let f := fun s => k / |s| - I s + q s
    let P := fun s => ∫ t in b..s, f t
    let y := fun s => (ξ s)⁻¹
    let E := fun s => Real.exp (printedJ D O R Φ d c Λ s v - ∫ t in s..b, q t)
    let x := |b| ^ (-k) * ∫ s in a..b, q s * |s| ^ k / E s
    ξ b = 1 ∧
      (∀ s ∈ Icc a b,
        HasDerivWithinAt y (f s * y s - q s) (Icc a b) s ∧
        HasDerivWithinAt (fun t => y t * Real.exp (-P t))
          (-(q s) * Real.exp (-P s)) (Icc a b) s) ∧
      (γ (a, v))⁻¹ = (|b| / |a|) ^ k * E a / γC a +
        (∫ s in a..b, q s * (|s| / |a|) ^ k * (E a / E s)) / γC a ∧
      (∫ s in a..b, q s * ξ s) = Real.log (1 + x) ∧
      Real.log (partialV D R (a, v)) = Real.log (partialV D R (b, v)) +
        (∫ s in a..b, |Λ| / 2 * γ (s, v) * (R (s, v) - |s| / 2)) + Real.log (1 + x) := by
  intro b k γ γC ξ q I f P y E x
  let T := characteristicRegion c Λ a v
  have hc' : c ≠ 0 := fun h => by simp [h] at hc
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hc' hΛ hv
  have hab : a ≤ b := (o2Mj_curveOrder hc hΛ ha hv).mp hstart
  have hvcLe (s : ℝ) (hs : s ∈ Icc a b) : vCurve c Λ s ≤ v :=
    (o2Mj_curveOrder hc hΛ (hs.2.trans_lt hb) hv).mpr hs.2
  have hline (s : ℝ) (hs : s ∈ Icc a b) : (s, v) ∈ T :=
    ⟨hs.1, hs.2, hvcLe s hs, le_rfl⟩
  have hcurve (s : ℝ) (hs : s ∈ Icc a b) : (s, vCurve c Λ s) ∈ T :=
    ⟨hs.1, hs.2, le_rfl, hvcLe s hs⟩
  have hγpos (p : ℝ × ℝ) (hp : p ∈ T) : 0 < γ p :=
    div_pos (hSol.2.2.2.2.2.1 p (hsub hp)) (hR p hp)
  have hξ (s : ℝ) (hs : s ∈ Icc a b) : 0 < ξ s :=
    div_pos (hγpos _ (hline s hs)) (hγpos _ (hcurve s hs))
  have hξb : ξ b = 1 := by
    dsimp only [ξ, γC, b]
    rw [Riid288.vCurve_uCurve hc hΛ hv, div_self (hγpos _ (hline b ⟨hab, le_rfl⟩)).ne']
  have hγCont : ContinuousOn γ T :=
    (hSol.2.2.1.continuousOn.mono hsub).div
      ((contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.mono hsub)
      (fun p hp => (hR p hp).ne')
  have hγCCont : ContinuousOn γC (Icc a b) :=
    hγCont.comp (continuousOn_id.prodMk ((Riixi300.vCurve_contDiffOn hc').continuousOn.mono
      (fun _ ht => ht.2.trans_lt hb))) hcurve
  have hq : ContinuousOn q (Icc a b) :=
    (continuousOn_const.mul continuousOn_id.abs).mul hγCCont
  have hlineCont : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hboot : characteristicRegion c Λ a v = Riixi300.regionIIBootXi c Λ a a v :=
    o2Id_characteristicRegion_eq_regionIIBootXi hb hv
  have hDensity := o2Mj_printedDensity_continuous hSol hsub
  rw [hboot] at hDensity
  have hJ3 := Riixi300.continuousOn_boot_vertical_integral hc' hΛ
    (show (a, v) ∈ regionII c Λ a from ⟨le_rfl, ha, hstart, hv⟩) hab hDensity
  rw [← hboot] at hJ3
  have hI : ContinuousOn I (Icc a b) :=
    ((o2Mj_printedJ1_continuous hSol hc hΛ hv hsub (fun p hp => (hR p hp).ne')).add
      (o2J2_boundaryContinuous hSol hΛ hc hb (fun t ht => hsub (hcurve t ht))
        (fun t ht => (hR _ (hcurve t ht)).ne'))).add (hJ3.comp hlineCont hline)
  have hrows := o2Id_terminalRepresentation (k := k) (I := I) (q := q)
    hab hb hq hI hξb hξ (o2Id_traceRiccati (d := d) hSol hc hΛ ha hv hstart hsub hR)
  obtain ⟨hderiv, hrepr, hlog⟩ := hrows
  change (ξ a)⁻¹ = (|b| / |a|) ^ k * E a +
    (∫ s in a..b, q s * (|s| / |a|) ^ k * (E a / E s)) at hrepr
  change (∫ s in a..b, q s * ξ s) = Real.log (1 + x) at hlog
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hγCne : γC a ≠ 0 := (hγpos _ (hcurve a haI)).ne'
  have hγinv : (γ (a, v))⁻¹ = (ξ a)⁻¹ / γC a := by
    dsimp only [ξ]
    rw [inv_div]
    field_simp [hγCne, (hγpos _ (hline a haI)).ne']
  refine ⟨hξb, hderiv, by rw [hγinv, hrepr, add_div], hlog, ?_⟩
  have hlogRadius := o2Id_logRadius_additive hSol hΛ hab
    (fun t ht => hsub (hline t ht)) (fun t ht => hR _ (hline t ht))
  have hξCont : ContinuousOn ξ (Icc a b) :=
    (hγCont.comp hlineCont hline).div hγCCont
      (fun t ht => (hγpos _ (hcurve t ht)).ne')
  have hA : ContinuousOn (fun t => |Λ| / 2 * γ (t, v) * (R (t, v) - |t| / 2)) (Icc a b) :=
    ((hγCont.comp hlineCont hline).const_mul _).mul
      ((hSol.2.2.2.1.continuousOn.comp hlineCont (fun t ht => hsub (hline t ht))).sub
        (continuousOn_id.abs.div_const _))
  have hqξ : IntervalIntegrable (fun t => q t * ξ t) volume a b :=
    (hq.mul hξCont).intervalIntegrable_of_Icc hab
  have hSplit : (∫ t in a..b, |Λ| / 2 * γ (t, v) * R (t, v)) =
      (∫ t in a..b, |Λ| / 2 * γ (t, v) * (R (t, v) - |t| / 2)) +
        ∫ t in a..b, q t * ξ t := by
    rw [← intervalIntegral.integral_add (hA.intervalIntegrable_of_Icc hab) hqξ]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hQ : q t * ξ t = |Λ| / 4 * |t| * γ (t, v) := by
      dsimp only [q, ξ]
      rw [mul_assoc, mul_div_cancel₀ _ (hγpos _ (hcurve t ht)).ne']
    change _ = |Λ| / 2 * γ (t, v) * (R (t, v) - |t| / 2) + q t * ξ t
    rw [hQ]
    ring
  change Real.log (partialV D R (a, v)) = Real.log (partialV D R (b, v)) +
    ∫ t in a..b, |Λ| / 2 * γ (t, v) * R (t, v) at hlogRadius
  rw [hlogRadius, hSplit, hlog, add_assoc]

end CriticalCollapse.Cond
