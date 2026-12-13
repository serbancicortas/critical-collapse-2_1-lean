module

public import Mathlib
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.GarfEight.Explicit

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set GarfExact DoubleNull

/-- Helper (Graph node `dv-log-gamma`, `(Ray v)` unfolded): if `∂_v r = 1/2` on `D` and `Q > 0`
is within-`D` differentiable and satisfies `∂_v (Q⁻¹ ∂_v r) = -Q⁻¹ r (∂_v φ)²`, then
`∂_v Q = 2 Q r (∂_v φ)²` (i.e. `∂_v log Q = r (∂_v φ)²/∂_v r`). -/
theorem partialV_of_ray {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {Q R φ : ℝ × ℝ → ℝ}
    (hQd : DifferentiableOn ℝ Q D) (hpos : ∀ p ∈ D, 0 < Q p)
    (hR : ∀ p ∈ D, partialV D R p = 1 / 2)
    (hray : ∀ p ∈ D, partialV D (fun q => (Q q)⁻¹ * partialV D R q) p =
      -((Q p)⁻¹ * R p * partialV D φ p ^ 2)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D Q p = 2 * Q p * R p * partialV D φ p ^ 2 := by
  have hcongr : EqOn (fun q => (Q q)⁻¹ * partialV D R q) (fun q => (Q q)⁻¹ * (1 / 2)) D :=
    fun q hq => by simp only [hR q hq]
  have h1 := hray p hp
  rw [partialV_congr hcongr hp] at h1
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivWithinAt Q L D p :=
    ⟨_, (hQd p hp).hasFDerivWithinAt⟩
  have hQp := hpos p hp
  have hinv : HasFDerivWithinAt (fun q => (Q q)⁻¹ * (1 / 2))
      ((1 / 2 : ℝ) • (-(Q p ^ 2)⁻¹ • L)) D p := by
    have := ((hasDerivAt_inv hQp.ne').comp_hasFDerivWithinAt p hL).mul_const (1 / 2 : ℝ)
    convert this using 1
    ext x
    simp
  rw [partialV_eq_of_hasFDerivWithinAt hinv (hD p hp)] at h1
  have hv : partialV D Q p = L (0, 1) := partialV_eq_of_hasFDerivWithinAt hL (hD p hp)
  rw [hv]
  simp only [smul_apply, smul_eq_mul] at h1
  field_simp at h1 ⊢
  nlinarith [h1]

/-- Helper: two positive within-`D0` differentiable functions with the same logarithmic
`v`-derivative `∂_v F = k F` and equal values on `Γ` agree on `D0` (fixed-`u` ODE uniqueness). -/
theorem eq_of_logDeriv {Q L k : ℝ × ℝ → ℝ}
    (hQd : DifferentiableOn ℝ Q D0) (hLd : DifferentiableOn ℝ L D0)
    (_hQp : ∀ p ∈ D0, 0 < Q p) (hLp : ∀ p ∈ D0, 0 < L p)
    (hQv : ∀ p ∈ D0, partialV D0 Q p = k p * Q p)
    (hLv : ∀ p ∈ D0, partialV D0 L p = k p * L p)
    (hΓ : ∀ t : ℝ, t < 0 → Q (t, t) = L (t, t)) : ∀ p ∈ D0, Q p = L p := by
  rintro ⟨u, v⟩ hp
  have huv : u ≤ v := hp.1
  have hv0 : v < 0 := hp.2
  have hmem : ∀ x ∈ Icc u v, ((u, x) : ℝ × ℝ) ∈ D0 := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hv0⟩
  have hι : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ((u, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) x :=
    fun x => (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
  have hmaps : MapsTo (fun y : ℝ => ((u, y) : ℝ × ℝ)) (Icc u v) D0 := hmem
  have hd : ∀ (F : ℝ × ℝ → ℝ), DifferentiableOn ℝ F D0 → ∀ x ∈ Icc u v,
      HasDerivWithinAt (fun y : ℝ => F (u, y)) (partialV D0 F (u, x)) (Icc u v) x := by
    intro F hF x hx
    obtain ⟨L', hL'⟩ : ∃ L' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivWithinAt F L' D0 (u, x) :=
      ⟨_, (hF _ (hmem x hx)).hasFDerivWithinAt⟩
    rw [partialV_eq_of_hasFDerivWithinAt hL' (garfExact_uniqueDiff _ (hmem x hx))]
    exact hL'.comp_hasDerivWithinAt (f := fun y : ℝ => ((u, y) : ℝ × ℝ)) x (hι x).hasDerivWithinAt hmaps
  rcases eq_or_lt_of_le huv with h | h
  · subst h
    exact hΓ u hv0
  have hq : ∀ x ∈ Icc u v, HasDerivWithinAt (fun y : ℝ => Q (u, y) / L (u, y)) 0 (Icc u v) x := by
    intro x hx
    have h1 := hd Q hQd x hx
    have h2 := hd L hLd x hx
    have h3 := h1.div h2 (hLp _ (hmem x hx)).ne'
    convert h3 using 1
    rw [hQv _ (hmem x hx), hLv _ (hmem x hx)]
    have := (hLp _ (hmem x hx)).ne'
    field_simp
    ring
  have hc := constant_of_derivWithin_zero (f := fun y : ℝ => Q (u, y) / L (u, y))
    (fun x hx => (hq x hx).differentiableWithinAt)
    (fun x hx => (hq x (Ico_subset_Icc_self hx)).derivWithin (uniqueDiffOn_Icc h x (Ico_subset_Icc_self hx))) v
    ⟨huv, le_rfl⟩
  have hu0 : u < 0 := lt_of_le_of_lt huv hv0
  have hLu := hLp (u, u) ⟨le_rfl, hu0⟩
  have hQu := hΓ u hu0
  have hLv' := hLp (u, v) hp
  rw [hQu, div_self hLu.ne'] at hc
  exact (div_eq_one_iff_eq hLv'.ne').1 hc

/-- Graph node `P:garfinkle-approximation-proposition#gamma-gar-formula` (arXiv v1 L.1075-1078):
let `Q = Ω²` be positive and `C¹` within `D₀` and satisfy `(Ray v)` at `Λ = 0` for
`r = r_Gar` and `φ = φ_Gar`, i.e. `∂_v(Q⁻¹ ∂_v r) = -Q⁻¹ r (∂_v φ)²`, and let `Ω = 1` on `Γ`.
Then for all `(u,v) ∈ D₀`, `γ_Gar = Ω²/∂_v r_Gar = 2((1+√(v/u))²/(4√(v/u)))^{2c²}`; moreover
`Ω² = Ω²_Gar`. -/
theorem gammaGarFormula_root (c : ℝ) (Q : ℝ × ℝ → ℝ)
    (hQ : ContDiffOn ℝ 1 Q garfinkleDomain)
    (hpos : ∀ p ∈ garfinkleDomain, 0 < Q p)
    (hray : ∀ p ∈ garfinkleDomain,
      partialV garfinkleDomain (fun q => (Q q)⁻¹ * partialV garfinkleDomain garfinkleR q) p =
        -((Q p)⁻¹ * garfinkleR p * partialV garfinkleDomain (garfinklePhi c) p ^ 2))
    (hΓ : ∀ t : ℝ, t < 0 → Q (t, t) = 1) :
    ∀ p ∈ garfinkleDomain,
      Q p / partialV garfinkleDomain garfinkleR p = garfinkleGamma c p ∧
      Q p / partialV garfinkleDomain garfinkleR p =
        2 * ((1 + Real.sqrt (p.2 / p.1)) ^ 2 / (4 * Real.sqrt (p.2 / p.1))) ^ (2 * c ^ 2) ∧
      Q p = garfinkleOmega2 c p := by
  have hsolR : ∀ p ∈ D0, partialV D0 radius p = 1 / 2 :=
    fun p hp => ((garfExact_radius_jet p).partials hp).2
  have hQd : DifferentiableOn ℝ Q D0 := hQ.differentiableOn (by norm_num)
  have hphi : ∀ p ∈ D0, partialV D0 (garfinklePhi c) p = partialV D0 (phi c) p :=
    fun p hp => partialV_congr (GarfProv.phi_eq c) hp
  have hQv : ∀ p ∈ D0, partialV D0 Q p = (2 * radius p * partialV D0 (phi c) p ^ 2) * Q p := by
    intro p hp
    have h := partialV_of_ray garfExact_uniqueDiff (R := radius) (φ := phi c) hQd hpos hsolR
      (fun q hq => by
        have this : partialV D0 (fun q => (Q q)⁻¹ * partialV D0 radius q) q =
            -((Q q)⁻¹ * radius q * partialV D0 (garfinklePhi c) q ^ 2) := hray q hq
        rw [hphi q hq] at this
        exact this) hp
    rw [h]; ring
  obtain ⟨-, -, -, -, -, -, hs⟩ := garfExact_solution c 2 le_rfl
  have hLv : ∀ p ∈ D0, partialV D0 (lapse c) p =
      (2 * radius p * partialV D0 (phi c) p ^ 2) * lapse c p := by
    intro p hp
    have h := partialV_of_ray garfExact_uniqueDiff (R := radius) (φ := phi c)
      ((garfExact_lapse_smooth c).2.1.differentiableOn (by simp)) (fun q _ => (garfExact_lapse_pos c q).1)
      hsolR (fun q hq => (hs q hq).2.2.2.2) hp
    rw [h]; ring
  have hΓL : ∀ t : ℝ, t < 0 → Q (t, t) = lapse c (t, t) := by
    intro t ht
    rw [hΓ t ht]
    exact ((GarfEight.garfinkleApproximationProposition_explicitSolution c).2 t ht).2.2.2.2.2.1.symm
  have hQL := eq_of_logDeriv hQd ((garfExact_lapse_smooth c).2.1.differentiableOn (by simp)) hpos
    (fun q _ => (garfExact_lapse_pos c q).1) hQv hLv hΓL
  intro p hp
  have hOm : Q p = garfinkleOmega2 c p := by
    rw [hQL p hp, ← GarfProv.lapse_eq c hp]
  have hv : partialV garfinkleDomain garfinkleR p = 1 / 2 := hsolR p hp
  have hG : Q p / partialV garfinkleDomain garfinkleR p = garfinkleGamma c p := by
    rw [hOm, hv]
    unfold garfinkleOmega2
    rw [show partialV garfinkleDomain garfinkleR p = 1 / 2 from hv]
    ring
  refine ⟨hG, ?_, hOm⟩
  rw [hG]
  rfl

end CriticalCollapse.ReadyC178
