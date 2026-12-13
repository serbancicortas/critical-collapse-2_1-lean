module

public import CriticalCollapse.Proofs.ZClass.Z1Z2
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section

/-!
# GT-CT-PERS-L, level 1: finiteness of `top₁(Δ(0,τ))`

Source: L.674-678 (tracked quantities) and L.772 ("Level 1 needs
no finiteness argument").

Conventions: `t = (u+v)/2`, `ρ = (v-u)/2`; all distances are Euclidean
in `(ρ,t)` (`ZClass.zDist`); `β = α - 1/2`, `α ∈ (1/2,1)`; `⟨f⟩ = [f]_β + [f]_w`
(`ZClass.zSemi`, weight the model `ρ`); `⟨u⟩_j = max_{|γ|=j} ⟨∂^γ u⟩`. The model triangle
`Δ(0,τ) = {0 ≤ u ≤ v ≤ τ}` (`centreTriangle 0 τ`) is, in `(ρ,t)` coordinates,
`rhoTDomain (centreTriangle 0 τ)`, which is the sideways triangle `Δ_{[0,τ]}`. Derivatives `∂ = (∂_ρ, ∂_t)` of the `(ρ,t)` fields are taken within
the closed set.
-/

namespace CriticalCollapse
namespace CentreExt

open Set ZClass
open scoped ENNReal

/-- (tracked quantity, model gauge, closed `Ω` in the `(ρ,t)` plane):
`top₁(Ω) := ⟨∂φ⟩_Ω + [∂ω]_{β,Ω} + [∂²r]_{β,Ω}`, `β = α - 1/2`. Each vector-valued seminorm is
the maximum over the components (`⟨u⟩_j := max_{|γ|=j} ⟨∂^γ u⟩`):
`∂φ = (∂_ρφ, ∂_tφ)`, `∂ω = (∂_ρω, ∂_tω)`, `∂²r = (∂_ρ²r, ∂_ρ∂_tr, ∂_t²r)`. The arguments
`ω r φ` are fields of `(ρ,t)`. -/
noncomputable def topOne (α : ℝ) (Ω : Set (ℝ × ℝ)) (ω r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  max (zSemi α Ω (partialU Ω φ)) (zSemi α Ω (partialV Ω φ)) +
  max (holderSemi (α - 1 / 2) Ω (partialU Ω ω)) (holderSemi (α - 1 / 2) Ω (partialV Ω ω)) +
  max (max (holderSemi (α - 1 / 2) Ω (partialU Ω (partialU Ω r)))
      (holderSemi (α - 1 / 2) Ω (partialU Ω (partialV Ω r))))
    (holderSemi (α - 1 / 2) Ω (partialV Ω (partialV Ω r)))

/-! ### Geometry of `Δ(0,τ)` in `(ρ,t)` coordinates -/

/-- `Δ(0,τ)` in `(ρ,t)` coordinates is the sideways triangle of `[0,τ]`. -/
theorem rhoTDomain_centreTriangle (τ : ℝ) :
    rhoTDomain (centreTriangle 0 τ) = sidewaysTriangle 0 τ := by
  ext q
  simp only [mem_rhoTDomain_iff, rhoTInv, centreTriangle, sidewaysTriangle, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith⟩

theorem isCompact_sidewaysTriangle (t₀ δ : ℝ) : IsCompact (sidewaysTriangle t₀ δ) := by
  have he : sidewaysTriangle t₀ δ = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ δ / 2} ∩
      {p | t₀ + p.1 ≤ p.2} ∩ {p | p.2 ≤ t₀ + δ - p.1} := by
    ext p; simp [sidewaysTriangle, and_assoc]
  have hcl : IsClosed (sidewaysTriangle t₀ δ) := by
    rw [he]
    exact (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le (continuous_const.add continuous_fst) continuous_snd)).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := δ / 2)).prod
    (isCompact_Icc (a := t₀) (b := t₀ + δ))).of_isClosed_subset hcl
    (fun p hp => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

theorem uniqueDiffOn_sidewaysTriangle {τ : ℝ} (hτ : 0 < τ) :
    UniqueDiffOn ℝ (sidewaysTriangle 0 τ) := by
  rw [← rhoTDomain_centreTriangle]
  exact uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ)

/-! ### Lipschitz implies finite Hölder and weighted seminorms (no smallness of the domain) -/

/-- `[f]_β ≤ L d^{1-β}` for an `L`-Lipschitz `f` on a set of diameter `≤ d`, `0 ≤ β ≤ 1`. -/
theorem holderSemi_le_of_lipschitz {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {β L d : ℝ}
    (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hd : ∀ x ∈ Ω, ∀ y ∈ Ω, zDist x y ≤ d)
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * zDist x y) :
    holderSemi β Ω f ≤ ENNReal.ofReal (L * d ^ (1 - β)) := by
  apply holderSemi_le_ofReal
  intro x hx y hy hxy
  have hz : 0 < zDist x y := zDist_pos hxy
  have hpow : zDist x y ^ (1 - β) ≤ d ^ (1 - β) :=
    Real.rpow_le_rpow hz.le (hd x hx y hy) (by linarith)
  have hsplit : zDist x y = zDist x y ^ (1 - β) * zDist x y ^ β := by
    rw [← Real.rpow_add hz]; simp
  calc |f x - f y| ≤ L * zDist x y := hf x hx y hy
    _ = L * zDist x y ^ (1 - β) * zDist x y ^ β := by rw [mul_assoc, ← hsplit]
    _ ≤ L * d ^ (1 - β) * zDist x y ^ β := by
        gcongr

/-- `[f]_w ≤ w^{1/2} L d^{1-α}` for an `L`-Lipschitz `f` on a set of diameter `≤ d` with
`ρ ≤ w`, `α ≤ 1`. -/
theorem weightedSemi_le_of_lipschitz {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {α L d w : ℝ}
    (hα1 : α ≤ 1) (hL : 0 ≤ L) (hd : ∀ x ∈ Ω, ∀ y ∈ Ω, zDist x y ≤ d)
    (hw : ∀ x ∈ Ω, x.1 ≤ w)
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * zDist x y) :
    weightedSemi α Ω f ≤ ENNReal.ofReal (w ^ (1 / 2 : ℝ) * (L * d ^ (1 - α))) := by
  apply weightedSemi_le_ofReal
  intro x hx y hy hz hzx
  have hx0 : 0 ≤ x.1 := by linarith
  have hpow : zDist x y ^ (1 - α) ≤ d ^ (1 - α) :=
    Real.rpow_le_rpow hz.le (hd x hx y hy) (by linarith)
  have hsplit : zDist x y = zDist x y ^ (1 - α) * zDist x y ^ α := by
    rw [← Real.rpow_add hz]; simp
  have hwx : x.1 ^ (1 / 2 : ℝ) ≤ w ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hx0 (hw x hx) (by norm_num)
  have hlip : |f x - f y| ≤ L * d ^ (1 - α) * zDist x y ^ α :=
    calc |f x - f y| ≤ L * zDist x y := hf x hx y hy
      _ = L * zDist x y ^ (1 - α) * zDist x y ^ α := by rw [mul_assoc, ← hsplit]
      _ ≤ L * d ^ (1 - α) * zDist x y ^ α := by gcongr
  calc x.1 ^ (1 / 2 : ℝ) * |f x - f y|
      ≤ w ^ (1 / 2 : ℝ) * (L * d ^ (1 - α) * zDist x y ^ α) := by
        have hw0 : 0 ≤ w ^ (1 / 2 : ℝ) := (Real.rpow_nonneg hx0 _).trans hwx
        gcongr
    _ = w ^ (1 / 2 : ℝ) * (L * d ^ (1 - α)) * zDist x y ^ α := by ring

/-- A `C¹` function on the sideways triangle `Δ_{[0,τ]}` (any `τ > 0`, no smallness) is
Lipschitz there for the Euclidean `(ρ,t)` distance. -/
theorem exists_lipschitz_sidewaysTriangle {τ : ℝ} (hτ : 0 < τ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (sidewaysTriangle 0 τ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ sidewaysTriangle 0 τ, ∀ y ∈ sidewaysTriangle 0 τ,
      |f x - f y| ≤ L * zDist x y := by
  set Ω := sidewaysTriangle 0 τ with hΩ
  have huniq : UniqueDiffOn ℝ Ω := uniqueDiffOn_sidewaysTriangle hτ
  have hcpt : IsCompact Ω := isCompact_sidewaysTriangle 0 τ
  have hU : ContDiffOn ℝ 0 (partialU Ω f) Ω :=
    DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hf) huniq
  have hV : ContDiffOn ℝ 0 (partialV Ω f) Ω :=
    DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hf) huniq
  obtain ⟨BU, hBU⟩ := hcpt.exists_bound_of_continuousOn hU.continuousOn
  obtain ⟨BV, hBV⟩ := hcpt.exists_bound_of_continuousOn hV.continuousOn
  set M : ℝ := max (max BU BV) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hpart : ∀ z ∈ Ω, |fderivWithin ℝ f Ω z ((1 : ℝ), (0 : ℝ))| ≤ M ∧
      |fderivWithin ℝ f Ω z ((0 : ℝ), (1 : ℝ))| ≤ M := by
    intro z hz
    have h1 := hBU z hz
    have h2 := hBV z hz
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left BU BV).trans (le_max_left _ _)),
      h2.trans ((le_max_right BU BV).trans (le_max_left _ _))⟩
  refine ⟨Real.sqrt 2 * M, by positivity, fun x hx y hy => ?_⟩
  exact abs_sub_le_of_partials (sidewaysTriangle_convex 0 τ)
    (hf.differentiableOn (by norm_num)) hpart hx hy

/-- C3X-Z1-type step, without `δ ≤ 1 C¹`
function on `Δ_{[0,τ]}` has finite `[·]_β` and finite `⟨·⟩`. -/
theorem zSemi_lt_top_of_contDiffOn_one {τ α : ℝ} (hτ : 0 < τ) (hα : 1 / 2 < α) (hα1 : α < 1)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (sidewaysTriangle 0 τ)) :
    holderSemi (α - 1 / 2) (sidewaysTriangle 0 τ) f < ⊤ ∧
      zSemi α (sidewaysTriangle 0 τ) f < ⊤ := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_sidewaysTriangle hτ hf
  have hd : ∀ x ∈ sidewaysTriangle 0 τ, ∀ y ∈ sidewaysTriangle 0 τ, zDist x y ≤ τ :=
    fun x hx y hy => zDist_le_of_mem_sidewaysTriangle hx hy
  have hw : ∀ x ∈ sidewaysTriangle 0 τ, x.1 ≤ τ / 2 := fun x hx => hx.2.1
  have hH : holderSemi (α - 1 / 2) (sidewaysTriangle 0 τ) f < ⊤ :=
    lt_of_le_of_lt (holderSemi_le_of_lipschitz (by linarith) hL hd hlip) ENNReal.ofReal_lt_top
  have hW : weightedSemi α (sidewaysTriangle 0 τ) f < ⊤ :=
    lt_of_le_of_lt (weightedSemi_le_of_lipschitz hα1.le hL hd hw hlip) ENNReal.ofReal_lt_top
  exact ⟨hH, ENNReal.add_lt_top.2 ⟨hH, hW⟩⟩

/-! ### GT-CT-PERS-L#level1-finite -/

/-- GT-CT-PERS-L#level1-finite: for `τ ∈ (0,a)`, if the model
triangle `Δ(0,τ) = {0 ≤ u ≤ v ≤ τ}` is a (compact) subset of `D` on which `φ, ω ∈ C²` and
`r ∈ C³`, then `top₁(Δ(0,τ)) < ∞`. The double-null fields `ω r φ` are written in `(ρ,t)`
coordinates (`pullbackRhoT`) on `Δ(0,τ)` in `(ρ,t)` coordinates (`rhoTDomain`), where the
seminorms of are measured; `α ∈ (1/2,1)`, `β = α - 1/2`. -/
theorem gtCtPersL_level1Finite {a τ α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hτ : τ ∈ Ioo 0 a)
    {D : Set (ℝ × ℝ)} (_hsub : centreTriangle 0 τ ⊆ D) {ω r φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (centreTriangle 0 τ)) (hω : ContDiffOn ℝ 2 ω (centreTriangle 0 τ))
    (hr : ContDiffOn ℝ 3 r (centreTriangle 0 τ)) :
    topOne α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT ω) (pullbackRhoT r)
      (pullbackRhoT φ) < ⊤ := by
  have hτ0 : 0 < τ := hτ.1
  have hφ' := contDiffOn_pullbackRhoT hφ
  have hω' := contDiffOn_pullbackRhoT hω
  have hr' := contDiffOn_pullbackRhoT hr
  rw [rhoTDomain_centreTriangle] at hφ' hω' hr' ⊢
  set Ω := sidewaysTriangle 0 τ with hΩ
  have huniq : UniqueDiffOn ℝ Ω := uniqueDiffOn_sidewaysTriangle hτ0
  have hfin := fun {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Ω) =>
    zSemi_lt_top_of_contDiffOn_one hτ0 hα hα1 hf
  have hφU : ContDiffOn ℝ 1 (partialU Ω (pullbackRhoT φ)) Ω :=
    DoubleNull.contDiffOn_partialU (n := 1) hφ' huniq
  have hφV : ContDiffOn ℝ 1 (partialV Ω (pullbackRhoT φ)) Ω :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ' huniq
  have hωU : ContDiffOn ℝ 1 (partialU Ω (pullbackRhoT ω)) Ω :=
    DoubleNull.contDiffOn_partialU (n := 1) hω' huniq
  have hωV : ContDiffOn ℝ 1 (partialV Ω (pullbackRhoT ω)) Ω :=
    DoubleNull.contDiffOn_partialV (n := 1) hω' huniq
  have hrU : ContDiffOn ℝ 2 (partialU Ω (pullbackRhoT r)) Ω :=
    DoubleNull.contDiffOn_partialU (n := 2) hr' huniq
  have hrV : ContDiffOn ℝ 2 (partialV Ω (pullbackRhoT r)) Ω :=
    DoubleNull.contDiffOn_partialV (n := 2) hr' huniq
  have hrUU : ContDiffOn ℝ 1 (partialU Ω (partialU Ω (pullbackRhoT r))) Ω :=
    DoubleNull.contDiffOn_partialU (n := 1) hrU huniq
  have hrUV : ContDiffOn ℝ 1 (partialU Ω (partialV Ω (pullbackRhoT r))) Ω :=
    DoubleNull.contDiffOn_partialU (n := 1) hrV huniq
  have hrVV : ContDiffOn ℝ 1 (partialV Ω (partialV Ω (pullbackRhoT r))) Ω :=
    DoubleNull.contDiffOn_partialV (n := 1) hrV huniq
  unfold topOne
  simp only [ENNReal.add_lt_top, max_lt_iff]
  exact ⟨⟨⟨(hfin hφU).2, (hfin hφV).2⟩, ⟨(hfin hωU).1, (hfin hωV).1⟩⟩,
    ⟨⟨(hfin hrUU).1, (hfin hrUV).1⟩, (hfin hrVV).1⟩⟩

/-- Consumer form of GT-CT-PERS-L#level1-finite (edge P:L737-definition): for a `C^k` double-null
solution (`k ≥ 2`) on `D ⊇ Δ(0,τ)`, `τ ∈ (0,a)`, with `ω = log Ω²`, `top₁(Δ(0,τ)) < ∞`. -/
theorem gtCtPersL_level1Finite_of_solution {k : ℕ} {Λ a τ α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1)
    (hτ : τ ∈ Ioo 0 a) {D : Set (ℝ × ℝ)} (hsub : centreTriangle 0 τ ⊆ D)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    topOne α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω2 p)))
      (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  obtain ⟨hk, _, hΩc, hrc, hφc, hΩpos, _⟩ := hsol
  have hk2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk3 : ((3 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 3 ≤ k + 1)
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    (hΩc.of_le hk2).log (fun p hp => (hΩpos p hp).ne')
  exact gtCtPersL_level1Finite hα hα1 hτ hsub ((hφc.of_le hk2).mono hsub) (hlog.mono hsub)
    ((hrc.of_le hk3).mono hsub)

end CentreExt
end CriticalCollapse
