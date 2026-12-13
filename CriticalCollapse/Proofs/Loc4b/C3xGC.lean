module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.ZClass.Basic
public import CriticalCollapse.Proofs.Loc4b.D1Third
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

/-!
# C3X-GC, clause (i): `C⁴` diagonal gauge maps preserve `𝒞³`

`𝒞³` is `Ω² ∈ C³`, `r ∈ C⁴`, `φ ∈ C³`, derivatives within the domain. The diagonal
map `(ū, v̄) ↦ (G ū, G v̄)` with `G` an increasing `C⁴` diffeomorphism of `[u₁, u₁+ℓ]`: the fields
transform as `r(G ū, G v̄) = r̄`, `φ(G ū, G v̄) = φ̄`, `Ω²(G ū, G v̄) = Ω̄² / (G′(ū) G′(v̄))`
(GT-32). Clause (i) is the class clause of GT-32 (`DoubleNull.contDiff_reparam_iff`) at `k = 3`
with `f = g = G`. Clauses (ii) (`⟨φ⟩₃`) and (iii) (`[∂⁴r]_β`, `[∂³ω]_β`) are not proved here.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set DoubleNull

open scoped ENNReal

/--: the weighted size `⟨f⟩_j` of all order-`j` derivatives in `(ρ,t)`;
`pd` uses the within-domain partials, with `true` denoting `∂ρ` and `false` denoting `∂t`.
The source defines the maximum over the `2^j` multi-indices; the iterated supremum over `Bool`
encodes that finite maximum in `ℝ≥0∞`. -/
noncomputable def c3xWeightedDerivativeSize (j : ℕ) (α : ℝ) (Ω : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ d : Fin j → Bool, ZClass.zSemi α Ω
    ((List.ofFn d).foldr (fun b g => pd Ω b g) f)

/-- and L.565–568: the unweighted Hölder size `[∂^j f]β` in `(ρ,t)`, with
within-domain derivatives. -/
noncomputable def c3xHolderDerivativeSize (j : ℕ) (β : ℝ) (Ω : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ d : Fin j → Bool, ZClass.holderSemi β Ω
    ((List.ofFn d).foldr (fun b g => pd Ω b g) f)

/--: the diagonal gauge map `(u,v) ↦ (G(u),G(v))`, written in the
`(ρ,t)` coordinates of the weighted seminorms. -/
noncomputable def diagonalGaugeRhoT (G : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((G (q.2 + q.1) - G (q.2 - q.1)) / 2,
    (G (q.2 + q.1) + G (q.2 - q.1)) / 2)

/-- Graph node C3X-GC, intermediate coordinate identity: the diagonal gauge map
agrees with composing the frozen `(ρ,t)` coordinate maps (`CentreExt.RhoTCoordinates`). -/
theorem c3xGC_diagonalGaugeRhoT_eq (G : ℝ → ℝ) (q : ℝ × ℝ) :
    diagonalGaugeRhoT G q =
      CentreExt.rhoTMap (G (CentreExt.rhoTInv q).1, G (CentreExt.rhoTInv q).2) := by
  rcases q with ⟨ρ, t⟩
  simp [diagonalGaugeRhoT, CentreExt.rhoTMap, CentreExt.rhoTInv]

/-- Graph node C3X-GC, intermediate domain identity: the `(ρ,t)` version of the
image of a double-null domain is the image under `diagonalGaugeRhoT` of its `(ρ,t)` domain. -/
theorem c3xGC_rhoTDomain_image (G : ℝ → ℝ) (Db : Set (ℝ × ℝ)) :
    CentreExt.rhoTDomain ((fun p => (G p.1, G p.2)) '' Db) =
      diagonalGaugeRhoT G '' CentreExt.rhoTDomain Db := by
  rw [CentreExt.rhoTDomain_eq_image, CentreExt.rhoTDomain_eq_image]
  ext q
  constructor
  · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨CentreExt.rhoTMap x, ⟨x, hx, rfl⟩, ?_⟩
    rw [c3xGC_diagonalGaugeRhoT_eq]
    simp [CentreExt.rhoTInv_rhoTMap]
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(G x.1, G x.2), ⟨x, hx, rfl⟩, ?_⟩
    rw [c3xGC_diagonalGaugeRhoT_eq]
    simp [CentreExt.rhoTInv_rhoTMap]

/-- Graph node C3X-GC, intermediate pulled-back field identity: a scalar field's
GT-32 diagonal transformation becomes composition with `diagonalGaugeRhoT` in `(ρ,t)`. -/
theorem c3xGC_pullback_field {G : ℝ → ℝ} {Db : Set (ℝ × ℝ)}
    {f fb : ℝ × ℝ → ℝ} (hfield : ∀ p ∈ Db, f (G p.1, G p.2) = fb p)
    {q : ℝ × ℝ} (hq : q ∈ CentreExt.rhoTDomain Db) :
    CentreExt.pullbackRhoT fb q =
      (CentreExt.pullbackRhoT f) (diagonalGaugeRhoT G q) := by
  have hp : CentreExt.rhoTInv q ∈ Db := hq
  have hcoord := congrArg CentreExt.rhoTInv (c3xGC_diagonalGaugeRhoT_eq G q)
  rw [CentreExt.rhoTInv_rhoTMap] at hcoord
  change fb (CentreExt.rhoTInv q) = f (CentreExt.rhoTInv (diagonalGaugeRhoT G q))
  calc fb (CentreExt.rhoTInv q) = f (G (CentreExt.rhoTInv q).1,
      G (CentreExt.rhoTInv q).2) := (hfield _ hp).symm
    _ = f (CentreExt.rhoTInv (diagonalGaugeRhoT G q)) := by rw [← hcoord]

/-- Graph node C3X-GC, intermediate seminorm conversion: an ordinary
Lipschitz bound gives a finite exponent-one `holderSemi1` seminorm. -/
theorem c3xGC_holderSemi1_le_of_lipschitz {J : Set ℝ} {g : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ u ∈ J, ∀ v ∈ J, |g u - g v| ≤ L * |u - v|) :
    ZClass.holderSemi1 1 J g ≤ ENNReal.ofReal L := by
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => iSup_le fun huv => ?_
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
  rw [Real.rpow_one, div_le_iff₀ hd]
  exact hlip u hu v hv

/-- Graph node C3X-GC, intermediate metric estimate: the derivative upper
bound in the source makes `G` Lipschitz on its interval. -/
theorem c3xGC_G_lipschitz {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I I')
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

/-- Graph node C3X-GC, intermediate metric estimate: a scalar Lipschitz bound
for `G` gives the same Euclidean Lipschitz constant for its diagonal action in `(ρ,t)`. -/
theorem c3xGC_diagonalGaugeRhoT_lipschitz {G : ℝ → ℝ} {I : Set ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ u ∈ I, ∀ v ∈ I, |G u - G v| ≤ L * |u - v|)
    {x y : ℝ × ℝ}
    (hx : x.2 - x.1 ∈ I ∧ x.2 + x.1 ∈ I)
    (hy : y.2 - y.1 ∈ I ∧ y.2 + y.1 ∈ I) :
    ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ≤
      L * ZClass.zDist x y := by
  have h1 := hLip (x.2 + x.1) hx.2 (y.2 + y.1) hy.2
  have h2 := hLip (x.2 - x.1) hx.1 (y.2 - y.1) hy.1
  have h1sq : (G (x.2 + x.1) - G (y.2 + y.1)) ^ 2 ≤
      L ^ 2 * ((x.2 + x.1) - (y.2 + y.1)) ^ 2 := by
    calc (G (x.2 + x.1) - G (y.2 + y.1)) ^ 2
        = |G (x.2 + x.1) - G (y.2 + y.1)| ^ 2 := by rw [sq_abs]
      _ ≤ (L * |(x.2 + x.1) - (y.2 + y.1)|) ^ 2 := by
        have hdif : 0 ≤ L * |(x.2 + x.1) - (y.2 + y.1)| -
            |G (x.2 + x.1) - G (y.2 + y.1)| := by linarith [h1]
        have hsum : 0 ≤ L * |(x.2 + x.1) - (y.2 + y.1)| +
            |G (x.2 + x.1) - G (y.2 + y.1)| := by positivity
        have := mul_nonneg hdif hsum
        nlinarith
      _ = L ^ 2 * ((x.2 + x.1) - (y.2 + y.1)) ^ 2 := by rw [mul_pow, sq_abs]
  have h2sq : (G (x.2 - x.1) - G (y.2 - y.1)) ^ 2 ≤
      L ^ 2 * ((x.2 - x.1) - (y.2 - y.1)) ^ 2 := by
    calc (G (x.2 - x.1) - G (y.2 - y.1)) ^ 2
        = |G (x.2 - x.1) - G (y.2 - y.1)| ^ 2 := by rw [sq_abs]
      _ ≤ (L * |(x.2 - x.1) - (y.2 - y.1)|) ^ 2 := by
        have hdif : 0 ≤ L * |(x.2 - x.1) - (y.2 - y.1)| -
            |G (x.2 - x.1) - G (y.2 - y.1)| := by linarith [h2]
        have hsum : 0 ≤ L * |(x.2 - x.1) - (y.2 - y.1)| +
            |G (x.2 - x.1) - G (y.2 - y.1)| := by positivity
        have := mul_nonneg hdif hsum
        nlinarith
      _ = L ^ 2 * ((x.2 - x.1) - (y.2 - y.1)) ^ 2 := by rw [mul_pow, sq_abs]
  have hgeom :
      ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ^ 2 =
        ((G (x.2 + x.1) - G (y.2 + y.1)) ^ 2 +
          (G (x.2 - x.1) - G (y.2 - y.1)) ^ 2) / 2 := by
    rw [ZClass.zDist_sq]
    simp [diagonalGaugeRhoT]
    ring
  have hgeom0 : ZClass.zDist x y ^ 2 =
      (((x.2 + x.1) - (y.2 + y.1)) ^ 2 +
        ((x.2 - x.1) - (y.2 - y.1)) ^ 2) / 2 := by
    rw [ZClass.zDist_sq]
    ring
  have hsq : ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ^ 2 ≤
      (L * ZClass.zDist x y) ^ 2 := by
    rw [hgeom, mul_pow, hgeom0]
    nlinarith
  have hr : 0 ≤ L * ZClass.zDist x y := mul_nonneg hL (ZClass.zDist_nonneg _ _)
  nlinarith [ZClass.zDist_nonneg (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y)]

/-- Graph node C3X-GC, intermediate radial comparison: the source bounds on
`G'` imply `c ρ ≤ ρ̄ ≤ c⁻¹ ρ` for its diagonal action in `(ρ,t)`. -/
theorem c3xGC_diagonalGaugeRhoT_rho_bounds {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 4 G Gi I I')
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
  have hLipG := c3xGC_G_lipschitz hG hupperDeriv
  have hGmono : G u ≤ G v := hG.strictMonoOn.monotoneOn hu hv huv
  have hupper := hLipG v hv u hu
  rw [abs_of_nonneg (sub_nonneg.mpr hGmono), abs_of_nonneg (sub_nonneg.mpr huv)] at hupper
  have hderivInv : ∀ y ∈ I', derivWithin Gi I' y ≤ c⁻¹ := by
    intro y hy
    have hx : Gi y ∈ I := hG.mapsTo_inv hy
    have hd := hG.derivWithin_inv_eq (by norm_num) hy
    rw [hd]
    exact (inv_le_inv₀ (hG.derivWithin_pos (by norm_num) hx) hc0).2 (hc (Gi y) hx).1
  have hLipInv := c3xGC_G_lipschitz hG.symm hderivInv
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

/-- Graph node C3X-GC, intermediate diagonal geometry: the gauge map is
`c⁻¹`-Lipschitz in the Euclidean `(ρ,t)` distance and changes the radial coordinate by a factor
between `c` and `c⁻¹`. -/
theorem c3xGC_diagonalGeometry {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {x y : ℝ × ℝ}
    (hxI : x.2 - x.1 ∈ I ∧ x.2 + x.1 ∈ I)
    (hyI : y.2 - y.1 ∈ I ∧ y.2 + y.1 ∈ I) (hxρ : 0 ≤ x.1) :
    ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ≤
      c⁻¹ * ZClass.zDist x y ∧
    c * x.1 ≤ (diagonalGaugeRhoT G x).1 ∧
      (diagonalGaugeRhoT G x).1 ≤ c⁻¹ * x.1 := by
  have hderiv : ∀ z ∈ I, derivWithin G I z ≤ c⁻¹ := fun z hz => (hc z hz).2
  have hLip := c3xGC_G_lipschitz hG hderiv
  refine ⟨c3xGC_diagonalGaugeRhoT_lipschitz (by positivity) hLip hxI hyI, ?_⟩
  exact c3xGC_diagonalGaugeRhoT_rho_bounds hc0 hG hc hxI hxρ

/-- Graph node C3X-GC, intermediate weight estimate: the radial comparison
implies that the barred `ρ^(1/2)` weight is bounded by `c^(-1/2)` times the unbarred weight. -/
theorem c3xGC_diagonalWeight_le {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {q : ℝ × ℝ} (hqI : q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (hqρ : 0 ≤ q.1) :
    q.1 ^ (1 / 2 : ℝ) ≤ (c⁻¹) ^ (1 / 2 : ℝ) *
      (diagonalGaugeRhoT G q).1 ^ (1 / 2 : ℝ) := by
  have hr := (c3xGC_diagonalGaugeRhoT_rho_bounds hc0 hG hc hqI hqρ).1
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

/-- Graph node C3X-GC, intermediate local-pair estimate: sufficiently short
barred pairs map to admissible unbarred weighted pairs. The general weighted seminorm transport
still needs the source's finite subdivision for pairs that are not this short. -/
theorem c3xGC_diagonal_smallPair_local {G Gi : ℝ → ℝ} {I I' : Set ℝ} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ x ∈ I, c ≤ derivWithin G I x ∧ derivWithin G I x ≤ c⁻¹)
    {x y : ℝ × ℝ} (hxI : x.2 - x.1 ∈ I ∧ x.2 + x.1 ∈ I)
    (hyI : y.2 - y.1 ∈ I ∧ y.2 + y.1 ∈ I) (hxρ : 0 ≤ x.1)
    (hsmall : ZClass.zDist x y ≤ c ^ 2 * x.1 / 2) :
    ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y) ≤
      (diagonalGaugeRhoT G x).1 / 2 := by
  obtain ⟨hdist, hrho, -⟩ := c3xGC_diagonalGeometry hc0 hG hc hxI hyI hxρ
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  calc ZClass.zDist (diagonalGaugeRhoT G x) (diagonalGaugeRhoT G y)
      ≤ c⁻¹ * ZClass.zDist x y := hdist
    _ ≤ c⁻¹ * (c ^ 2 * x.1 / 2) := by gcongr
    _ = c * x.1 / 2 := by field_simp [ne_of_gt hc0]
    _ ≤ (diagonalGaugeRhoT G x).1 / 2 := by nlinarith

/-- Graph node C3X-GC, intermediate logarithmic gauge identity: under the
positive lapse and GT-32 field law, `log Ω̄² = (log Ω²) ∘ (G×G) + log G' + log G'`. -/
theorem c3xGC_logOmega2_gauge {G Gi : ℝ → ℝ}
    {Db : Set (ℝ × ℝ)} {I I' : Set ℝ} {Ω2 Ω2b : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hsub : Db ⊆ I ×ˢ I)
    (hΩ : ∀ q ∈ Db, Ω2 (G q.1, G q.2) =
      Ω2b q / (derivWithin G I q.1 * derivWithin G I q.2))
    (hΩpos : ∀ q ∈ Db, 0 < Ω2 (G q.1, G q.2))
    {q : ℝ × ℝ} (hq : q ∈ Db) :
    Real.log (Ω2b q) = Real.log (Ω2 (G q.1, G q.2)) +
      (Real.log (derivWithin G I q.1) + Real.log (derivWithin G I q.2)) := by
  have hqI := hsub hq
  have hd1 : 0 < derivWithin G I q.1 := hG.derivWithin_pos (by norm_num) hqI.1
  have hd2 : 0 < derivWithin G I q.2 := hG.derivWithin_pos (by norm_num) hqI.2
  have hden : derivWithin G I q.1 * derivWithin G I q.2 ≠ 0 := (mul_pos hd1 hd2).ne'
  have hbar : Ω2b q = Ω2 (G q.1, G q.2) *
      (derivWithin G I q.1 * derivWithin G I q.2) := by
    rw [hΩ q hq]
    field_simp
  rw [hbar, Real.log_mul (hΩpos q hq).ne' (mul_pos hd1 hd2).ne',
    Real.log_mul hd1.ne' hd2.ne']

/-- Graph node C3X-GC, intermediate coordinate form of the logarithmic gauge
identity on the pulled-back barred domain. -/
theorem c3xGC_logOmega2_pullback {G Gi : ℝ → ℝ} {I I' : Set ℝ}
    {Db : Set (ℝ × ℝ)} {Ω2 Ω2b : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I I') (hsub : Db ⊆ I ×ˢ I)
    (hΩ : ∀ p ∈ Db, Ω2 (G p.1, G p.2) =
      Ω2b p / (derivWithin G I p.1 * derivWithin G I p.2))
    (hΩpos : ∀ p ∈ Db, 0 < Ω2 (G p.1, G p.2))
    {q : ℝ × ℝ} (hq : q ∈ CentreExt.rhoTDomain Db) :
    Real.log (CentreExt.pullbackRhoT Ω2b q) =
      Real.log (CentreExt.pullbackRhoT Ω2 (diagonalGaugeRhoT G q)) +
        (Real.log (derivWithin G I (CentreExt.rhoTInv q).1) +
          Real.log (derivWithin G I (CentreExt.rhoTInv q).2)) := by
  have hp : CentreExt.rhoTInv q ∈ Db := hq
  have hlog := c3xGC_logOmega2_gauge hG hsub hΩ hΩpos hp
  have hcoord := congrArg CentreExt.rhoTInv (c3xGC_diagonalGaugeRhoT_eq G q)
  rw [CentreExt.rhoTInv_rhoTMap] at hcoord
  simpa only [CentreExt.pullbackRhoT_apply, hcoord] using hlog

/-- Graph node C3X-GC, intermediate composition estimate: a finite Hölder
seminorm stays finite under a Lipschitz pullback using the source's Euclidean distance
`ZClass.zDist`. -/
theorem c3xGC_holderSemi_comp_lipschitz {β L : ℝ} {S T : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hmap : ∀ x ∈ S, F x ∈ T)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ZClass.zDist (F x) (F y) ≤ L * ZClass.zDist x y)
    (hf : ZClass.holderSemi β T f < ⊤) :
    ZClass.holderSemi β S (f ∘ F) ≤
      ENNReal.ofReal (L ^ β * (ZClass.holderSemi β T f).toReal) := by
  apply ZClass.holderSemi_le_ofReal
  intro x hx y hy hxy
  have hfin : ZClass.holderSemi β T f ≠ ⊤ := ne_of_lt hf
  have hcomp := ZClass.abs_sub_le_holderSemi hfin (hmap x hx) (hmap y hy)
  have hdist : 0 ≤ ZClass.zDist x y := ZClass.zDist_nonneg _ _
  calc |(f ∘ F) x - (f ∘ F) y|
      ≤ (ZClass.holderSemi β T f).toReal * ZClass.zDist (F x) (F y) ^ β := by
        simpa only [Function.comp_apply] using hcomp
    _ ≤ (ZClass.holderSemi β T f).toReal * (L * ZClass.zDist x y) ^ β :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ZClass.zDist_nonneg _ _) (hlip x hx y hy) hβ)
          ENNReal.toReal_nonneg
    _ = L ^ β * (ZClass.holderSemi β T f).toReal * ZClass.zDist x y ^ β := by
        rw [Real.mul_rpow hL hdist]
        ring

/-- Graph node C3X-GC, intermediate composition estimate: a weighted Hölder
seminorm composes when the pullback controls the weight and maps each local weighted pair to a
local weighted pair, before the source's subdivision argument. -/
theorem c3xGC_weightedSemi_comp_local {α C W : ℝ} {S T : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hmap : ∀ x ∈ S, F x ∈ T)
    (hweight : ∀ x ∈ S, x.1 ^ (1 / 2 : ℝ) ≤ W * (F x).1 ^ (1 / 2 : ℝ))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, ZClass.zDist (F x) (F y) ≤ C * ZClass.zDist x y)
    (hlocal : ∀ x ∈ S, ∀ y ∈ S, 0 < ZClass.zDist x y →
      ZClass.zDist x y ≤ x.1 / 2 → ZClass.zDist (F x) (F y) ≤ (F x).1 / 2)
    (hf : ZClass.weightedSemi α T f < ⊤) :
    ZClass.weightedSemi α S (f ∘ F) ≤
      ENNReal.ofReal (W * C ^ α * (ZClass.weightedSemi α T f).toReal) := by
  apply ZClass.weightedSemi_le_ofReal
  intro x hx y hy hxy hxySmall
  have hfin : ZClass.weightedSemi α T f ≠ ⊤ := ne_of_lt hf
  by_cases hF : F x = F y
  · simp [Function.comp_apply, hF]
    positivity
  have hFxy : 0 < ZClass.zDist (F x) (F y) := ZClass.zDist_pos hF
  have hFbound := ZClass.weighted_le_weightedSemi hfin (hmap x hx) (hmap y hy)
    hFxy (hlocal x hx y hy hxy hxySmall)
  have hpow : ZClass.zDist (F x) (F y) ^ α ≤
      (C * ZClass.zDist x y) ^ α :=
    Real.rpow_le_rpow (ZClass.zDist_nonneg _ _) (hdist x hx y hy) hα
  have hsplit : (C * ZClass.zDist x y) ^ α = C ^ α * ZClass.zDist x y ^ α :=
    Real.mul_rpow hC (ZClass.zDist_nonneg _ _)
  calc x.1 ^ (1 / 2 : ℝ) * |(f ∘ F) x - (f ∘ F) y|
      ≤ W * ((F x).1 ^ (1 / 2 : ℝ) * |f (F x) - f (F y)|) := by
        rw [Function.comp_apply, Function.comp_apply]
        calc x.1 ^ (1 / 2 : ℝ) * |f (F x) - f (F y)|
            ≤ (W * (F x).1 ^ (1 / 2 : ℝ)) * |f (F x) - f (F y)| :=
              mul_le_mul_of_nonneg_right (hweight x hx) (abs_nonneg _)
          _ = W * ((F x).1 ^ (1 / 2 : ℝ) * |f (F x) - f (F y)|) := by ring
    _ ≤ W * ((ZClass.weightedSemi α T f).toReal *
          ZClass.zDist (F x) (F y) ^ α) := mul_le_mul_of_nonneg_left hFbound hW
    _ ≤ W * ((ZClass.weightedSemi α T f).toReal *
          (C * ZClass.zDist x y) ^ α) := by
        gcongr
    _ = W * C ^ α * (ZClass.weightedSemi α T f).toReal *
          ZClass.zDist x y ^ α := by rw [hsplit]; ring

/-- Graph node C3X-GC, intermediate composition estimate for the source class
`𝒵` under the stated local-pair geometry. -/
theorem c3xGC_zSemi_comp_local {α C W : ℝ} {S T : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hβ : 0 ≤ α - 1 / 2) (hα : 0 ≤ α) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hmap : ∀ x ∈ S, F x ∈ T)
    (hweight : ∀ x ∈ S, x.1 ^ (1 / 2 : ℝ) ≤ W * (F x).1 ^ (1 / 2 : ℝ))
    (hdist : ∀ x ∈ S, ∀ y ∈ S, ZClass.zDist (F x) (F y) ≤ C * ZClass.zDist x y)
    (hlocal : ∀ x ∈ S, ∀ y ∈ S, 0 < ZClass.zDist x y →
      ZClass.zDist x y ≤ x.1 / 2 → ZClass.zDist (F x) (F y) ≤ (F x).1 / 2)
    (hf : ZClass.zSemi α T f < ⊤) :
    ZClass.zSemi α S (f ∘ F) ≤
      ENNReal.ofReal (C ^ (α - 1 / 2) *
        (ZClass.holderSemi (α - 1 / 2) T f).toReal) +
      ENNReal.ofReal (W * C ^ α * (ZClass.weightedSemi α T f).toReal) := by
  have hH : ZClass.holderSemi (α - 1 / 2) T f < ⊤ :=
    lt_of_le_of_lt le_self_add hf
  have hWf : ZClass.weightedSemi α T f < ⊤ :=
    lt_of_le_of_lt le_add_self hf
  have hHcomp := c3xGC_holderSemi_comp_lipschitz hβ hC hmap hdist hH
  have hWcomp := c3xGC_weightedSemi_comp_local hα hC hW hmap hweight hdist hlocal hWf
  calc ZClass.zSemi α S (f ∘ F)
      = ZClass.holderSemi (α - 1 / 2) S (f ∘ F) +
          ZClass.weightedSemi α S (f ∘ F) := rfl
      _ ≤ ENNReal.ofReal (C ^ (α - 1 / 2) *
          (ZClass.holderSemi (α - 1 / 2) T f).toReal) +
        ENNReal.ofReal (W * C ^ α * (ZClass.weightedSemi α T f).toReal) :=
          add_le_add hHcomp hWcomp

/-- Graph node C3X-GC, clause (i): let `G` be an increasing `C⁴`
diffeomorphism of `I = [u₁, u₁+ℓ]` onto an interval `I'` (inverse `Gi`) with `G(u₁) = u₁` and
`c ≤ G′ ≤ c⁻¹`, let `Db ⊆ I × I` and `D = (G × G)(Db)`, and let the barred fields be the
diagonal-gauge transforms of `(Ω², r, φ)`. Then `(Ω², r, φ)` is `𝒞³` on `D`
(`Ω² ∈ C³`, `r ∈ C⁴`, `φ ∈ C³`) iff `(Ω̄², r̄, φ̄)` is `𝒞³` on `Db`. -/
theorem c3xGC_preservesC3 {G Gi : ℝ → ℝ} {u₁ ℓ c : ℝ}
    {I' : Set ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u₁ (u₁ + ℓ)) I')
    (_hG0 : G u₁ = u₁)
    (_hc : ∀ x ∈ Icc u₁ (u₁ + ℓ), c ≤ derivWithin G (Icc u₁ (u₁ + ℓ)) x ∧
      derivWithin G (Icc u₁ (u₁ + ℓ)) x ≤ c⁻¹)
    {Db D : Set (ℝ × ℝ)} (hsub : Db ⊆ Icc u₁ (u₁ + ℓ) ×ˢ Icc u₁ (u₁ + ℓ))
    (himg : D = (fun q => (G q.1, G q.2)) '' Db)
    {Ω2 r φ Ω2b rb φb : ℝ × ℝ → ℝ}
    (hr : ∀ q ∈ Db, r (G q.1, G q.2) = rb q) (hφ : ∀ q ∈ Db, φ (G q.1, G q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (G q.1, G q.2) =
      Ω2b q / (derivWithin G (Icc u₁ (u₁ + ℓ)) q.1 * derivWithin G (Icc u₁ (u₁ + ℓ)) q.2)) :
    (ContDiffOn ℝ (3 : ℕ) Ω2 D ∧ ContDiffOn ℝ (4 : ℕ) r D ∧ ContDiffOn ℝ (3 : ℕ) φ D) ↔
      (ContDiffOn ℝ (3 : ℕ) Ω2b Db ∧ ContDiffOn ℝ (4 : ℕ) rb Db ∧
        ContDiffOn ℝ (3 : ℕ) φb Db) :=
  contDiff_reparam_iff (k := 3) ⟨hG, hG, hsub, himg⟩ hr hφ hΩ

end Loc4b
end CriticalCollapse
