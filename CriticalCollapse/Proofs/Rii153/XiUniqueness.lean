module

public import CriticalCollapse.Proofs.Rii153.Gamma
public import CriticalCollapse.Proofs.Rii153.EnergyGeometry
public import CriticalCollapse.Proofs.XiOde.ApproxXiOde
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Rii153

open Set RiiX2

/-- Graph node RII-GA (RII-MAIN-GAPS §3, arXiv v1 L.1360–1362):
the actual source C-curve and its inverse describe the same horizontal
source slices. The proof uses no property of an approximate solution. -/
theorem paperCurve_le_iff {Λ c u v : ℝ} (hΛ : Λ < 0) (hu : u < 0) (hv : v < 0) :
    XiOde.paperCurve Λ c u ≤ v ↔ u ≤ curveU |Λ| (c ^ 2) v := by
  have hq : 0 < c ^ 2 + 2 := by positivity
  simpa only [XiOde.paperCurve,XiOde.sourceCurve,energyCurve,energyInverse,curveU,
    curveK,abs_of_neg hv] using
    (energyCurve_le_iff (curveK_pos (abs_pos.mpr hΛ.ne)) hq hu.le hv :
      energyCurve (curveK |Λ| (c ^ 2)) (c ^ 2 + 2) u ≤ v ↔
        u ≤ energyInverse (curveK |Λ| (c ^ 2)) (c ^ 2 + 2) v)

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), arXiv v1 L.1426–1437):
any source approximate-system solution equals the closed gamma formula.
The predecessor xi ODE is obtained from the landed theorem, and every
slice regularity, derivative and endpoint datum is derived from the
source system on its actual region. -/
theorem riiGa_uniqueness {Λ c a : ℝ} (hΛ : Λ < 0)
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    (S : XiOde.RegionApproximateSystem a Λ (c ^ 2) (regionAlpha (c ^ 2)) (XiOde.paperCurve Λ c)) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      S.xi p * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 = gammaA |Λ| (c ^ 2) p := by
  intro p hp
  have hs : curveU |Λ| (c ^ 2) p.2 < 0 := curveU_neg (abs_pos.mpr hΛ.ne) hp.2.2
  have hps : p.1 ≤ curveU |Λ| (c ^ 2) p.2 := (paperCurve_le_iff hΛ hp.1.2 hp.2.2).1 hp.2.1
  have ha : a ≤ curveU |Λ| (c ^ 2) p.2 := hp.1.1.trans hps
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
    exact (XiOde.approxXiOde_hasDerivWithinAt hΛ S (hm ht)).mono hm
  have hC : S.xi (curveU |Λ| (c ^ 2) p.2,p.2) = 1 := by
    have hi : XiOde.paperCurve Λ c (curveU |Λ| (c ^ 2) p.2) = p.2 := by
      have he := energyCurve_inverse
        (curveK_pos (q := c ^ 2) (abs_pos.mpr hΛ.ne))
        (show 0 < c ^ 2 + 2 by positivity) hp.2.2.le
      simpa only [XiOde.paperCurve,XiOde.sourceCurve,energyCurve,energyInverse,curveU,
        curveK,abs_of_neg hp.2.2] using he
    have h := S.xi_C _ ⟨ha,hs⟩
    rwa [hi] at h
  exact riiGa_uniqueSlice hΛ hc hc1 hp.2.2 ha hf hd hC p.1 ⟨hp.1.1,hps⟩

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), source L.1378):
the second approximate unknown is uniquely the v logarithmic derivative
of the xi obtained from the explicit gamma formula. -/
theorem riiGa_thetaUniqueness {Λ c a : ℝ} (hΛ : Λ < 0)
    (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    (S : XiOde.RegionApproximateSystem a Λ (c ^ 2) (regionAlpha (c ^ 2)) (XiOde.paperCurve Λ c)) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      S.q p = partialV (XiOde.regionII a (XiOde.paperCurve Λ c))
        (fun p => Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1)) p := by
  have he : EqOn (fun p => Real.log (S.xi p))
      (fun p => Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1))
      (XiOde.regionII a (XiOde.paperCurve Λ c)) := by
    intro p hp
    have hΓ : curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 ≠ 0 := by
      dsimp [curveGamma]
      exact mul_ne_zero (div_ne_zero (by norm_num) (abs_ne_zero.mpr hΛ.ne))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.2.ne) _).ne'
    change Real.log (S.xi p) = Real.log (gammaA |Λ| (c ^ 2) p / curveGamma |Λ| (regionAlpha (c ^ 2)) p.1)
    rw [← riiGa_uniqueness hΛ hc hc1 S p hp,mul_div_cancel_right₀ _ hΓ]
  intro p hp
  rw [← S.v_equation p hp]
  exact DoubleNull.partialV_congr he hp

end CriticalCollapse.Rii153
