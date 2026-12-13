module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.YClass.Defs
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Model.DomainOfDependence

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP Geom

set_option autoImplicit false

/-- Graph node COV-NEGFAM (COVERING L.183-200; arXiv v1 L.2361, L.2399, L.2862):
on every cone of an admissible standing background, the retained negative
eps-cone members with their endpoint radius comparisons, a uniform C³ bound
and parameter limits of their inverse-radius data, and full-triangle
developments. `η` precedes the background; the thresholds `U, W` follow
the coefficients and precede the cone, width and fields. -/
def COV_NEGFAM : Prop :=
  ∀ (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n),
  ∃ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC (b0c n)) / 4)),
  ∀ κ CE CI : ℝ,
  ∃ U ∈ Ioo (0 : ℝ) 1, ∃ W > 0,
  ∀ uIn₀ ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) W,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
  IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
  let q := b0c n ^ 2
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₀
  let VFlat := VSharp / 2
  ∀ u₁ ∈ Ioo uIn₀ 0,
  let R := rbg (u₁, VFlat)
  let T := bnTildeV n u₁ V₀ Ωbg rbg
  let cut := fun ε w => Function.invFunOn (T ε) (Icc 0 V₀) w
  ∃ Cd > 0, ∃ εMG > 0, ∃ εStar ∈ Ioc 0 (min 1 (eps1 u₁)),
  ∃ extra : List ℝ, (∀ a ∈ extra, 0 < a) ∧
  ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
  let X := fun ε => K ε (cut ε VSharp)
  let Cc := Cd * |u₁|^(-η)
  let hc := b0Par_c_sq_mem n hn
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
  let e := familyThreshold (eps1 u₁) (κ * VSharp * |u₁|^(2 * η) / (16 * Cd))
    (κ * VFlat * |u₁|^η / (8 * Cc)) εStar εMG (1 / Real.logb 2 (1 / UF)) extra
  let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
  let φ₀ := initialScalar n u₁ V₀ rbg φbg
  let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
  (∀ ε ∈ Ioo 0 εStar,
    u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
    IsDoubleNullSolution 3 Λ (kM u₁ (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
    r ε (u₁, u₁) = 0 ∧
    (∀ v ∈ Icc u₁ (X ε), 0 < partialV (kM u₁ (uEps ε) (X ε)) (r ε) (u₁, v))) ∧
  (∀ ε ∈ Ioo 0 εStar,
    |r ε (u₁, K ε 0) - rbg (u₁, 0)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η) ∧
    |r ε (u₁, X ε) - rbg (u₁, VSharp)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) ∧
  (∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (φMinus lam) ≤ M) ∧
  (∀ lam₀ ∈ Ioc (-e) 0, ∀ ρ ∈ Icc 0 R,
    Tendsto (fun lam => φMinus lam ρ) (𝓝[Ioc (-e) 0] lam₀) (𝓝 (φMinus lam₀ ρ))) ∧
  (∀ lam ∈ Ioo (-e) 0, ∃ ΩT rT ψT : ℝ × ℝ → ℝ,
    IsDevelopment 3 Λ R (d (-lam)) (domainOfDependence R) ΩT rT ψT)

end CriticalCollapse.Skel
