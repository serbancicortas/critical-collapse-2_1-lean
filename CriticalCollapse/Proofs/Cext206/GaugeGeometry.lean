module

public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull Loc4b
open scoped ENNReal

/-- Graph node CTX-GC:
G lipschitz for the source C³ local gauge.
This first-order geometric argument needs only within-domain C³ regularity. -/
theorem ctxGc_G_lipschitz {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hderiv : ∀ x ∈ I, derivWithin G I x ≤ c⁻¹) :
    ∀ x ∈ I, ∀ y ∈ I, |G x - G y| ≤ c⁻¹ * |x - y| := by
  intro x hx y hy
  have hdiff : ∀ z ∈ I,
      HasDerivWithinAt G (derivWithin G I z) I z :=
    fun z hz => hG.hasDerivWithinAt (by norm_num) hz
  have hbound : ∀ z ∈ I,
      ‖derivWithin G I z‖ ≤ c⁻¹ := by
    intro z hz
    rw [Real.norm_eq_abs, abs_of_pos (hG.derivWithin_pos (by norm_num) hz)]
    exact hderiv z hz
  have hkey := hG.ordConnected.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound hx hy
  simpa [Real.norm_eq_abs, abs_sub_comm, mul_comm] using hkey

/-- Graph node CTX-GC:
diagonalGaugeRhoT rho bounds for the source C³ local gauge.
This first-order geometric argument needs only within-domain C³ regularity. -/
theorem ctxGc_diagonalGaugeRhoT_rho_bounds {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {q : ℝ × ℝ} (hqI : q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (hqρ : 0 ≤ q.1) :
    c * q.1 ≤ (diagonalGaugeRhoT G q).1 ∧
      (diagonalGaugeRhoT G q).1 ≤ c⁻¹ * q.1 := by
  let u := q.2 - q.1
  let v := q.2 + q.1
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hu : u ∈ I := by simpa [u] using hqI.1
  have hv : v ∈ I := by simpa [v] using hqI.2
  have hupperDeriv : ∀ x ∈ I, derivWithin G I x ≤ c⁻¹ := fun x hx => (hc x hx).2
  have hLipG := ctxGc_G_lipschitz hG hupperDeriv
  have hGmono : G u ≤ G v := hG.strictMonoOn.monotoneOn hu hv huv
  have hupper := hLipG v hv u hu
  rw [abs_of_nonneg (sub_nonneg.mpr hGmono), abs_of_nonneg (sub_nonneg.mpr huv)] at hupper
  have hderivInv : ∀ y ∈ I', derivWithin Gi I' y ≤ c⁻¹ := by
    intro y hy
    have hx : Gi y ∈ I := hG.mapsTo_inv hy
    have hd := hG.derivWithin_inv_eq (by norm_num) hy
    rw [hd]
    exact (inv_le_inv₀ (hG.derivWithin_pos (by norm_num) hx) hc0).2 (hc (Gi y) hx).1
  have hLipInv := ctxGc_G_lipschitz hG.symm hderivInv
  have hlower0 := hLipInv (G v) (hG.mapsTo hv) (G u) (hG.mapsTo hu)
  rw [hG.leftInvOn hv, hG.leftInvOn hu,
    abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr hGmono)] at hlower0
  have hlower : c * (v - u) ≤ G v - G u := by
    have hmul := mul_le_mul_of_nonneg_left hlower0 hc0.le
    calc c * (v - u) ≤ c * (c⁻¹ * (G v - G u)) := hmul
      _ = G v - G u := by field_simp [ne_of_gt hc0]
  constructor
  · dsimp [diagonalGaugeRhoT, u, v]
    nlinarith
  · dsimp [diagonalGaugeRhoT, u, v]
    nlinarith [hupper]

/-- Graph node CTX-GC:
diagonalGeometry for the source C³ local gauge.
This first-order geometric argument needs only within-domain C³ regularity. -/
theorem ctxGc_diagonalGeometry {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {x y : ℝ × ℝ}
    (hxI : x.2 - x.1 ∈ I ∧ x.2 + x.1 ∈ I)
    (hyI : y.2 - y.1 ∈ I ∧ y.2 + y.1 ∈ I) (hxρ : 0 ≤ x.1) :
    ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ≤
      c⁻¹ * ZClass.zDist x y ∧
    c * x.1 ≤ (diagonalGaugeRhoT G x).1 ∧
      (diagonalGaugeRhoT G x).1 ≤ c⁻¹ * x.1 := by
  have hderiv : ∀ z ∈ I, derivWithin G I z ≤ c⁻¹ := fun z hz => (hc z hz).2
  have hLip := ctxGc_G_lipschitz hG hderiv
  refine ⟨c3xGC_diagonalGaugeRhoT_lipschitz (by positivity) hLip hxI hyI, ?_⟩
  exact ctxGc_diagonalGaugeRhoT_rho_bounds hc0 hG hc hxI hxρ

/-- Graph node CTX-GC:
diagonalWeight le for the source C³ local gauge.
This first-order geometric argument needs only within-domain C³ regularity. -/
theorem ctxGc_diagonalWeight_le {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {q : ℝ × ℝ} (hqI : q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (hqρ : 0 ≤ q.1) :
    q.1 ^ (1 / 2 : ℝ) ≤ (c⁻¹) ^ (1 / 2 : ℝ) *
      (diagonalGaugeRhoT G q).1 ^ (1 / 2 : ℝ) := by
  have hr := (ctxGc_diagonalGaugeRhoT_rho_bounds hc0 hG hc hqI hqρ).1
  have hout0 : 0 ≤ (diagonalGaugeRhoT G q).1 := by nlinarith
  have hcInv0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hleDiv : q.1 ≤ (diagonalGaugeRhoT G q).1 / c :=
    (le_div_iff₀ hc0).2 (by nlinarith [hr])
  have hle : q.1 ≤ c⁻¹ * (diagonalGaugeRhoT G q).1 := by
    simpa [div_eq_mul_inv, mul_comm] using hleDiv
  calc q.1 ^ (1 / 2 : ℝ)
      ≤ (c⁻¹ * (diagonalGaugeRhoT G q).1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hqρ hle (by norm_num)
    _ = (c⁻¹) ^ (1 / 2 : ℝ) *
        (diagonalGaugeRhoT G q).1 ^ (1 / 2 : ℝ) := Real.mul_rpow hcInv0 hout0

/-- Graph node CTX-GC:
diagonal smallPair local for the source C³ local gauge.
This first-order geometric argument needs only within-domain C³ regularity. -/
theorem ctxGc_diagonal_smallPair_local {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {x y : ℝ × ℝ} (hxI : x.2 - x.1 ∈ I ∧ x.2 + x.1 ∈ I)
    (hyI : y.2 - y.1 ∈ I ∧ y.2 + y.1 ∈ I) (hxρ : 0 ≤ x.1)
    (hsmall : ZClass.zDist x y ≤ c ^ 2 * x.1 / 2) :
    ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ≤
      (diagonalGaugeRhoT G x).1 / 2 := by
  obtain ⟨hdist, hrho, -⟩ := ctxGc_diagonalGeometry hc0 hG hc hxI hyI hxρ
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  calc ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y)
      ≤ c⁻¹ * ZClass.zDist x y := hdist
    _ ≤ c⁻¹ * (c ^ 2 * x.1 / 2) := by gcongr
    _ = c * x.1 / 2 := by field_simp [ne_of_gt hc0]
    _ ≤ (diagonalGaugeRhoT G x).1 / 2 := by nlinarith

end CriticalCollapse.Cext206.Gauge3
