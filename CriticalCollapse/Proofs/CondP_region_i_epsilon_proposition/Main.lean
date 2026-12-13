module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.CommonWitness
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BootstrapBounds
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.ChartFields
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.WeightedMonotonicity
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.NullRestriction
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.LossWeights
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BondiRadius
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_gamma_difference
public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge
public import CriticalCollapse.Proofs.RiEps.DomainRegularity

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 NCData DoubleNull RrChainB RiEps
open scoped Function

private def WeightedBondiAt (RIε : Set (ℝ × ℝ)) (C cε : ℝ)
    (Ω2ε rε φε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
  let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
  |bondiDr1 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
  |bondiDr2 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
  |bondiDr3 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
  |γBarε p| ≤ C ∧
  |bondiDr1 RIε rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
  |bondiDr2 RIε rε γBarε p| ≤
    C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
  |bondiDr3 RIε rε γBarε p| ≤
    C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
  |bondiDr1 RIε rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
  |bondiDr2 RIε rε φε p| ≤
    C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
  |bondiDr3 RIε rε φε p| ≤
    C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
  |partialU RIε φε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
  |bondiDr1 RIε rε (partialU RIε φε) p| ≤
    C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
  |bondiDr2 RIε rε (partialU RIε φε) p| ≤ C * |p.1 * p.2| ^ (-(3 / 2) : ℝ)

private def WeightedBondi (RIε : Set (ℝ × ℝ)) (C cε : ℝ)
    (Ω2ε rε φε : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ RIε, WeightedBondiAt RIε C cε Ω2ε rε φε p

private def BondiWeightedBounds (D : Set (ℝ × ℝ)) (CB cε : ℝ)
    (Ω2ε rε φε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let u := |p.1|
  let v := |p.2|
  let X := |p.1 / p.2|
  let w := X ^ (cε ^ 2)
  let γε := lapseGamma D Ω2ε rε
  let γBarε := lapseGammaBar D rε
  |bondiDr1 D rε γε p| ≤ CB * w / v ^ (1 : ℕ) ∧
  |bondiDr2 D rε γε p| ≤ CB * w / v ^ (2 : ℕ) ∧
  |bondiDr3 D rε γε p| ≤ CB * w / v ^ (3 : ℕ) ∧
  |γBarε p| ≤ CB ∧
  |γε p| ≤ CB * w ∧
  |bondiDr2 D rε γBarε p| ≤ CB * w * u / v ^ (2 - 1 : ℕ) ∧
  |bondiDr3 D rε γBarε p| ≤ CB * w * u / v ^ (3 - 1 : ℕ) ∧
  |bondiDr1 D rε φε p| ≤ CB / (Real.sqrt u * Real.sqrt v * v ^ (1 - 1 : ℕ)) ∧
  |bondiDr2 D rε φε p| ≤ CB / (Real.sqrt u * Real.sqrt v * v ^ (2 - 1 : ℕ)) ∧
  |bondiDr3 D rε φε p| ≤ CB / (Real.sqrt u * Real.sqrt v * v ^ (3 - 1 : ℕ)) ∧
  |partialU D φε p| ≤ CB / u ∧
  |bondiDr1 D rε (partialU D φε) p| ≤ CB / u ^ 2 * X ^ (1 / 2 : ℝ) ∧
  |bondiDr2 D rε (partialU D φε) p| ≤ CB / u ^ 3 * X ^ (3 / 2 : ℝ)

/-- Rewrite the pulled-back Bondi weights and use the radius equation at order one. -/
private theorem weightedBondiAt_of_bounds
    {D : Set (ℝ × ℝ)} {Λ C CB cε : ℝ} {Ω2ε rε φε : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2ε rε φε) (hClosure : D ⊆ closure (interior D))
    (hp : p ∈ D) (hr : 0 ≤ rε p) (hv : 0 < |p.2|) (hu₀ : 0 < |p.1|)
    (hCb : CB ≤ C) (hCbar : |Λ| * CB ≤ C)
    (hBounds : BondiWeightedBounds D CB cε Ω2ε rε φε p) :
    WeightedBondiAt D C cε Ω2ε rε φε p := by
  obtain ⟨hG1, hG2, hG3, hH, hG, hH2, hH3, hF1, hF2, hF3, hU, hU1, hU2⟩ := hBounds
  dsimp only [WeightedBondiAt]
  let u := |p.1|
  let v := |p.2|
  let X := |p.1 / p.2|
  let w := X^(cε^2)
  have hAbs : |p.1 * p.2| = u*v := abs_mul _ _
  have scalarWeight (k : ℕ) :=
    frozenBondi_scalar_weight (C := CB) hu₀ hv k
  have nullWeight (k : ℕ) (t : ℝ) :
      CB / u^k * X^t = CB * (u^(-(k : ℝ) + t) * v^(-t)) := by
    rw [show X = u/v from abs_div _ _]
    exact frozenBondi_null_weight hu₀ hv k t
  have hM {x y : ℝ} (h : x ≤ CB*y) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hCb hy)
  refine ⟨hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity), hH.trans hCb,
    ?_, hM ?_ (by positivity), hM ?_ (by positivity),
    hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity),
    hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity)⟩
  · convert hG1 using 1
    rw [pow_one, div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_one]
    ring
  · convert hG2 using 1
    rw [div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_two]
    ring
  · convert hG3 using 1
    rw [div_eq_mul_inv, Real.rpow_neg hv.le, ← Real.rpow_natCast v 3]
    norm_num <;> ring
  · rw [frozenBondiDr1GammaBar hSol hClosure hp, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr]
    calc
      _ ≤ |Λ| * rε p * (CB * w) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (|Λ| * CB) * (rε p * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCbar (by positivity)
  · convert hH2 using 1
    rw [pow_one, div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_one]
    ring
  · convert hH3 using 1
    rw [div_eq_mul_inv, Real.rpow_neg hv.le, Real.rpow_two]
    ring
  · convert hF1 using 1
    rw [scalarWeight 0, hAbs,
      Real.mul_rpow hu₀.le hv.le]
    norm_num
  · convert hF2 using 1
    rw [scalarWeight 1]
    norm_num
  · convert hF3 using 1
    rw [scalarWeight 2]
    norm_num
  · convert hU using 1
    rw [div_eq_mul_inv, Real.rpow_neg hu₀.le, Real.rpow_one]
  · convert hU1 using 1
    rw [nullWeight 2]
    norm_num <;> simp [u, v]
  · convert hU2 using 1
    rw [nullWeight 3, hAbs, Real.mul_rpow hu₀.le hv.le]
    norm_num <;> simp [u, v]

private def NullDifferences (RIε D_bg : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ) : Prop :=
  let uEps := uEpsVal ε
  let α := alphaC c
  let N : ℝ := n
  ∀ p ∈ RIε,
    let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
    let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
    let δφ : ℝ × ℝ → ℝ := fun q => φε q - (1 - ε) * φ q
    let δr : ℝ × ℝ → ℝ := fun q => rε q - r q
    let wL : ℝ := riDiffWeight n η p
    (∫ v' in p.1..p.2,
        (partialV RIε φε (p.1, v') - (1 - ε) * partialV D_bg φ (p.1, v')) ^ 2) +
      (∫ u' in p.1..min p.2 uEps,
        (partialU RIε φε (u', p.2) - (1 - ε) * partialU D_bg φ (u', p.2)) ^ 2) ≤
        C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
    |Real.log (γε p) -
        Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
      C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
    |partialV RIε rε p - partialV D_bg r p| ≤
      C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
    |partialU RIε rε p - partialU D_bg r p| ≤
      C * (ε * wL * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|)) ∧
    |δr p| ≤ C * (ε * wL * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|)) ∧
    |partialV RIε (partialV RIε rε) p - partialV D_bg (partialV D_bg r) p| ≤
      C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
    |partialU RIε (partialV RIε rε) p - partialU D_bg (partialV D_bg r) p| ≤
      C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2)) ∧
    |partialU RIε (partialU RIε rε) p - partialU D_bg (partialU D_bg r) p| ≤
      C * (ε * wL * |p.1|) ∧
    |δφ p| ≤ C * (ε * wL * min (r p * |p.1| ^ (e1Exponent c))
      (min (r p ^ 3 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
            |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
        (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
            |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
    |partialU RIε δφ p| ≤ C * (ε * wL * min (|p.1| ^ (e1Exponent c))
      (min (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
            |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
        (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
            |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
    |partialV RIε δφ p| ≤ C * (ε * wL *
      (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
    |partialU RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
      (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
    |partialV RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
      (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1))) ∧
    |partialU RIε (partialU RIε δφ) p| ≤
      C * (ε * |p.1| ^ (-2 : ℝ) * |p.1 / p.2| ^ ((1 / 2 : ℝ) + η / (10 * N))) ∧
    |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
    |partialV RIε γε p - partialV D_bg γ_bg p| ≤
      C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
    |partialV RIε (partialV RIε γε) p - partialV D_bg (partialV D_bg γ_bg) p| ≤
      C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)))

/-- The bootstrap bounds have already been converted to the full paper background. -/
private def NullBootstrapBounds (RIε D_bg : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ) : Prop :=
  let uEps := uEpsVal ε
  let α := alphaC c
  let N : ℝ := n
  ∀ p ∈ RIε,
    let γε := lapseGamma RIε Ω2ε rε
    let γ_bg := lapseGamma D_bg Ω2 r
    (∫ v' in p.1..p.2,
        (partialV RIε φε (p.1, v') - (1 - ε) * partialV D_bg φ (p.1, v')) ^ 2) +
      (∫ u' in p.1..min p.2 uEps,
        (partialU RIε φε (u', p.2) - (1 - ε) * partialU D_bg φ (u', p.2)) ^ 2) ≤
        C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
    |Real.log (γε p) -
        Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
      C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
    |partialV RIε rε p - partialV D_bg r p| ≤
      C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)))

/-- Pointwise estimates used in the frozen double-null differences. -/
private def PointwiseBounds (D : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (rs φs rε φε : ℝ × ℝ → ℝ) : Prop :=
  let δφ := scalarDifference φs φε ε
  let δr := radiusDifference rs rε
  let α := alphaC c
  let e₁ := 1 + α / (2 * c^2) - α
  let loss := η / (10 * (n : ℝ))
  ∀ p ∈ D,
    let r := rs p
    let u := |p.1|
    let v := |p.2|
    let X := |p.1 / p.2|
    let Z := u^(c^2 - (1 / 2 : ℝ)) * v^(-c^2 - (1 / 2 : ℝ)) * X^loss
    |δφ p| ≤ C * ε * min (r * u^(e₁ - loss)) (min (r^3 * Z) (r^2 * Z * v)) ∧
    |partialU D δφ p| ≤ C * ε * min (u^(e₁ - loss)) (min (r^2 * Z) (r * Z * v)) ∧
    |partialV D δφ p| ≤ C * ε * r^2 * Z ∧
    |partialU D (partialV D δφ) p| ≤ C * ε * r * Z ∧
    |partialV D (partialV D δφ) p| ≤ C * ε * r * X^(c^2 + loss) / v ∧
    |partialU D (partialU D δφ) p| ≤
      C * ε * u^(-2 : ℝ) * X^((1 / 2 : ℝ) + loss) ∧
    |δr p| ≤ C * ε * min (r^3 * X^(c^2 + loss)) (r^2 * u) ∧
    |partialU D δr p| ≤ C * ε * min (r^2 * X^(c^2 + loss)) (r * u) ∧
    |partialU D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + loss) ∧
    |partialV D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + 1 + loss) ∧
    |partialU D (partialU D δr) p| ≤ C * ε * u^(1 - loss)

private theorem nullDifferences_of_bounds
    {D B E : Set (ℝ × ℝ)} {Λ c η ε C CBt CP CG : ℝ} {n : ℕ}
    {Ωs rs φs Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ}
    (hDB : D ⊆ B) (hDE : D ⊆ E)
    (hSol : IsDoubleNullSolution 3 Λ D Ω2ε rε φε)
    (hSource : IsDoubleNullSolution 3 Λ B Ωs rs φs)
    (hBgSol : IsDoubleNullSolution 3 Λ E Ω2 r φ)
    (hPos : ∀ p ∈ D, 0 < partialV D rε p)
    (hSlopeT : ∀ p ∈ B, 0 < partialV B rs p)
    (hRadius : ∀ p ∈ E, 0 ≤ r p)
    (hREq : EqOn rs r B) (hFEq : EqOn φs φ B)
    (hGEq : EqOn (lapseGamma B Ωs rs) (lapseGamma E Ω2 r) B)
    (hBgGamma : ContDiffOn ℝ 2 (lapseGamma E Ω2 r) E)
    (hCoord : ∀ p ∈ D, 0 < |p.2| ∧ 0 < |p.1| ∧ |p.1| ≤ 1 ∧ 1 ≤ |p.1 / p.2|)
    (hε : 0 < ε) (hη : 0 < η) (hCP : 0 < CP)
    (hCt : CBt ≤ C) (hCp : CP ≤ C) (hCg : CG ≤ C)
    (hBoot : NullBootstrapBounds D E n c η ε CBt Ω2 r φ Ω2ε rε φε)
    (hPoint : PointwiseBounds D n c η ε CP rs φs rε φε)
    (hGamma : ∀ p ∈ D, ∀ i : ℕ, i ≤ 2 →
      |((partialV D)^[i] (fun q => lapseGamma D Ω2ε rε q - lapseGamma B Ωs rs q)) p| ≤
        CG * ε * |p.2| ^ (-(i : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * (n : ℝ)))) :
    NullDifferences D E n c η ε C Ω2 r φ Ω2ε rε φε := by
  have hREg2 : ContDiffOn ℝ 2 r E := hBgSol.2.2.2.1.of_le (by norm_num)
  intro p hp
  dsimp only
  have hpB := hDB hp
  have hr := hRadius p (hDE hp)
  obtain ⟨hv, hu₀, hu₁, hX₁⟩ := hCoord p hp
  have hl : 0 ≤ η / (10 * (n : ℝ)) := div_nonneg hη.le (by positivity)
  have hLoss := frozenPointwise_weight_le (R := r p) (d := c^2) (e := e1Exponent c)
    hv hu₀ hu₁ hX₁ (abs_div p.1 p.2) hl hr
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hLoss
  have hRBg := frozenNull_derivatives hDE hSol.2.1 hBgSol.2.1 hREg2 (hREq.mono hDB)
  have hRSub := frozenNull_sub hSol.2.1
    (hSol.2.2.2.1.of_le (by norm_num)) ((hSource.2.2.2.1.of_le (by norm_num)).mono hDB)
  have hDelta : EqOn (RiEps.scalarDifference φs φε ε)
      (fun q => φε q - (1-ε)*φ q) D := by
    intro q hq
    simp only [RiEps.scalarDifference, hFEq (hDB hq)]
  have hGammaBg := frozenNull_derivatives hDE hSol.2.1 hBgSol.2.1 hBgGamma (hGEq.mono hDB)
  have hGammaSub := frozenNull_sub hSol.2.1
    (f := lapseGamma D Ω2ε rε)
    (g := lapseGamma B Ωs rs)
    ((Gt36.gt36_forward_regularity hSol hPos).2.1.of_le (by norm_num))
    (((Gt36.gt36_forward_regularity hSource hSlopeT).2.1.of_le (by norm_num)).mono hDB)
  obtain ⟨tE, tG, tR⟩ := hBoot p hp
  obtain ⟨s0, sU, sV, sUV, sVV, sUU, r0, rU, rUV, rVV, rUU⟩ := hPoint p hp
  rw [hDelta hp, hREq hpB] at s0
  rw [partialU_congr hDelta hp, hREq hpB] at sU
  rw [partialV_congr hDelta hp, hREq hpB] at sV
  rw [partialU_congr (fun q hq => partialV_congr hDelta hq) hp, hREq hpB] at sUV
  rw [partialV_congr (fun q hq => partialV_congr hDelta hq) hp, hREq hpB] at sVV
  rw [partialU_congr (fun q hq => partialU_congr hDelta hq) hp] at sUU
  unfold RiEps.radiusDifference at r0 rU rUV rVV rUU
  rw [hREq hpB] at r0
  rw [hRSub.1 hp] at rU
  rw [hRSub.2.2.2.1 hp] at rUV
  rw [hRSub.2.2.2.2 hp] at rVV
  rw [hRSub.2.2.1 hp] at rUU
  dsimp only at rU rUV rVV rUU
  rw [hRBg.1 hp, hREq hpB] at rU
  rw [hRBg.2.2.2.1 hp, hREq hpB] at rUV
  rw [hRBg.2.2.2.2 hp, hREq hpB] at rVV
  rw [hRBg.2.2.1 hp] at rUU
  have g0 := hGamma p hp 0 (by decide)
  have g1 := hGamma p hp 1 (by decide)
  have g2 := hGamma p hp 2 (by decide)
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply'] at g0 g1 g2
  rw [hGEq hpB] at g0
  rw [hGammaSub.2.1 hp] at g1
  rw [hGammaSub.2.2.2.2 hp] at g2
  dsimp only at g1 g2
  rw [hGammaBg.2.1 hp] at g1
  rw [hGammaBg.2.2.2.2 hp] at g2
  have hbt {x y : ℝ} (h : x ≤ CBt*y) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hCt hy)
  have hpt {x y z : ℝ} (h : x ≤ CP*ε*y) (hyz : y ≤ z) (hz : 0 ≤ z) :
      x ≤ C*(ε*z) := calc
    x ≤ CP*ε*y := h
    _ ≤ CP*ε*z := mul_le_mul_of_nonneg_left hyz (by positivity)
    _ = CP*(ε*z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCp (by positivity)
  have hgt {x y : ℝ} (h : x ≤ CG*y) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hCg hy)
  rw [mul_assoc (CP*ε)] at rVV rUV sV sUV sUU
  rw [mul_assoc (CP*ε), mul_div_assoc (CP*ε)] at sVV
  refine ⟨hbt tE (by positivity), hbt tG (by positivity), hbt tR (by positivity),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hgt ?_ (by positivity), hgt ?_ (by positivity), hgt ?_ (by positivity)⟩
  · simpa only [riDiffWeight, mul_assoc] using hpt rU l1 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt r0 l2 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt rVV l3 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt rUV l4 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt rUU l5 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt s0 l6 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt sU l7 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt sV l8 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt sUV l9 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt sVV l10 (by positivity)
  · simpa only [riDiffWeight, mul_assoc] using hpt sUU le_rfl (by positivity)
  · convert g0 using 1
    norm_num <;> ring
  · convert g1 using 1
    norm_num <;> ring
  · convert g2 using 1
    norm_num <;> ring

private def BondiDifferencesAt (RIε D_bg : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let α := alphaC c
  let N : ℝ := n
  let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
  let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
  let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
  let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
  |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
  |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
    C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
  |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
    C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
  |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
  |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
    C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
  |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
    C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
  |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
    C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
  |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
    C * (ε * r p * |p.2| ^ (-1 : ℝ) *
      |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
  |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
    C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
  |bondiDr1 RIε rε (partialU RIε φε) p -
      (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
    C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))

private def BondiDifferences (RIε D_bg : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ RIε, BondiDifferencesAt RIε D_bg n c η ε C Ω2 r φ Ω2ε rε φε p

private def BondiDifferenceBounds (RIε D_bg : Set (ℝ × ℝ)) (n : ℕ) (c η ε C : ℝ)
    (Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let α := alphaC c
  let N : ℝ := n
  let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
  let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
  let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
  let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
  |γε p - γ_bg p| ≤ C * ε * |p.2| ^ (-((0 : ℕ) : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)) ∧
  |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
    C * ε * |p.2| ^ (-((1 : ℕ) : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)) ∧
  |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
    C * ε * |p.2| ^ (-((2 : ℕ) : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)) ∧
  |γBarε p - γBar_bg p| ≤ C * ε * r p * |p.1| ^ (1 - η / (10 * N)) ∧
  |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
    C * ε * r p ^ (2 - 1 : ℕ) * |p.1 / p.2| ^ (c ^ 2 + ((1 : ℕ) : ℝ) - 1 + η / (10 * N)) ∧
  |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
    C * ε * r p ^ (2 - 2 : ℕ) * |p.1 / p.2| ^ (c ^ 2 + ((2 : ℕ) : ℝ) - 1 + η / (10 * N)) ∧
  |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
    C * ε * r p * |p.2| ^ (1 - ((1 : ℕ) : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)) ∧
  |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
    C * ε * r p * |p.2| ^ (1 - ((2 : ℕ) : ℝ)) * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)) ∧
  |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
    C * ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N)) ∧
  |bondiDr1 RIε rε (partialU RIε φε) p -
      (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
    C * ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))

/-- Normalize the pulled-back Bondi difference weights and enlarge the constant. -/
private theorem bondiDifferencesAt_of_bounds
    {D E : Set (ℝ × ℝ)} {C CB c η ε : ℝ} {n : ℕ}
    {Ω2 r φ Ω2ε rε φε : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hCb : CB ≤ C) (hε : 0 < ε) (hr : 0 ≤ r p)
    (hBounds : BondiDifferenceBounds D E n c η ε CB Ω2 r φ Ω2ε rε φε p) :
    BondiDifferencesAt D E n c η ε C Ω2 r φ Ω2ε rε φε p := by
  obtain ⟨hg0, hg1, hg2, hbar, hγbar1, hγbar2, hφ1, hφ2, hn0, hn1⟩ := hBounds
  dsimp only [BondiDifferencesAt]
  have hM {x y : ℝ} (h : x ≤ CB*y) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hCb hy)
  refine ⟨hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity),
    hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity),
    hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity), hM ?_ (by positivity)⟩
  · convert hg0 using 1
    norm_num <;> ring
  · convert hg1 using 1
    norm_num <;> ring
  · convert hg2 using 1
    norm_num <;> ring
  · convert hbar using 1
    ring
  · convert hγbar1 using 1
    norm_num <;> ring
  · norm_num at hγbar2
    rw [show c^2 + 2 - 1 + η / (10 * (n : ℝ)) =
      c^2 + 1 + η / (10 * (n : ℝ)) by ring] at hγbar2
    convert hγbar2 using 1 <;> ring
  · convert hφ1 using 1
    norm_num <;> ring
  · convert hφ2 using 1
    norm_num <;> ring
  · convert hn0 using 1
    ring
  · convert hn1 using 1
    ring

private def IncomingConvergence (RIε D_bg : Set (ℝ × ℝ)) (uIn C_in ε : ℝ)
    (r φ rε φε : ℝ × ℝ → ℝ) : Prop :=
  (∀ v : ℝ, (uIn, v) ∈ RIε → ∃ v' : ℝ, (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
  (∀ v v' : ℝ, (uIn, v) ∈ RIε → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
    |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
    |bondiDr1 RIε rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
    |bondiDr2 RIε rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε)

/-- Incoming chart comparisons descend to the unique radius preimage on the full background. -/
private theorem incomingConvergence_of_chart
    {D B E : Set (ℝ × ℝ)} {uIn ε CIin C_in : ℝ}
    {r φ rs φs rε φε : ℝ × ℝ → ℝ}
    (hBE : B ⊆ E) (hREq : EqOn rs r B)
    (hBgin : StrictMonoOn (fun v => r (uIn, v)) (BondiConv2.fixedUSlice E uIn))
    (hε : 0 < ε) (hCi : CIin ≤ C_in)
    (eF0 : ∀ p ∈ D, (φε ∘ Function.invFunOn (Gt36.bondiMap rε) D) (Gt36.bondiMap rε p) = φε p)
    (eF1 : ∀ p ∈ D,
      partialV (Gt36.bondiMap rε '' D) (φε ∘ Function.invFunOn (Gt36.bondiMap rε) D)
        (Gt36.bondiMap rε p) = bondiDr1 D rε φε p)
    (eF2 : ∀ p ∈ D,
      ((partialV (Gt36.bondiMap rε '' D))^[2] (φε ∘ Function.invFunOn (Gt36.bondiMap rε) D))
        (Gt36.bondiMap rε p) = bondiDr2 D rε φε p)
    (bF0 : ∀ p ∈ B, (φs ∘ Function.invFunOn (Gt36.bondiMap rs) B) (Gt36.bondiMap rs p) = φ p)
    (bF1 : ∀ p ∈ B,
      partialV (Gt36.bondiMap rs '' B) (φs ∘ Function.invFunOn (Gt36.bondiMap rs) B)
        (Gt36.bondiMap rs p) = bondiDr1 E r φ p)
    (bF2 : ∀ p ∈ B,
      ((partialV (Gt36.bondiMap rs '' B))^[2] (φs ∘ Function.invFunOn (Gt36.bondiMap rs) B))
        (Gt36.bondiMap rs p) = bondiDr2 E r φ p)
    (hConv : ∀ ρ : ℝ, (uIn, ρ) ∈ Gt36.bondiMap rε '' D →
      (uIn, ρ) ∈ Gt36.bondiMap rs '' B ∧
      ∀ i : ℕ, i ≤ 2 →
        |((partialV (Gt36.bondiMap rε '' D))^[i] (φε ∘ Function.invFunOn (Gt36.bondiMap rε) D)) (uIn, ρ) -
          ((partialV (Gt36.bondiMap rs '' B))^[i] (φs ∘ Function.invFunOn (Gt36.bondiMap rs) B)) (uIn, ρ)| ≤ CIin * ε) :
    IncomingConvergence D E uIn C_in ε r φ rε φε := by
  constructor
  · intro v hv
    have hm : (uIn, rε (uIn,v)) ∈ Gt36.bondiMap rε '' D :=
      mem_image_of_mem _ hv
    obtain ⟨⟨p, hp, hP⟩, _⟩ := hConv _ hm
    have hFst : p.1 = uIn := congrArg Prod.fst hP
    have hSnd : rs p = rε (uIn,v) := congrArg Prod.snd hP
    have hPair : (uIn,p.2) = p := Prod.ext hFst.symm rfl
    exact ⟨p.2, by rw [hPair]; exact hBE hp, by rw [hPair, ← hREq hp, hSnd]⟩
  · intro v v' hv hv' hEqual
    have hm : (uIn, rε (uIn,v)) ∈ Gt36.bondiMap rε '' D :=
      mem_image_of_mem _ hv
    obtain ⟨⟨p, hp, hP⟩, hdiff⟩ := hConv _ hm
    have hFst : p.1 = uIn := congrArg Prod.fst hP
    have hSnd : rs p = rε (uIn,v) := congrArg Prod.snd hP
    have hPair : (uIn,p.2) = p := Prod.ext hFst.symm rfl
    have hS : (uIn,p.2) ∈ E := by rw [hPair]; exact hBE hp
    have hRes : r (uIn,p.2) = r (uIn,v') := by rw [hPair, ← hREq hp, hSnd, hEqual]
    have hvs := hBgin.injOn hS hv' hRes
    have tp : p = (uIn,v') := by rw [← hvs]; exact hPair.symm
    have t0 := hdiff 0 (by decide)
    have t1 := hdiff 1 (by decide)
    have t2 := hdiff 2 (by decide)
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply'] at t0 t1 t2
    have hCt' : CIin * ε ≤ C_in * ε := mul_le_mul_of_nonneg_right hCi hε.le
    have hf0 := bF0 p hp
    have hf1 := bF1 p hp
    have hf2 := bF2 p hp
    have hImg : Gt36.bondiMap rs p = (uIn, rε (uIn,v)) := hP
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hf2
    rw [hImg, tp] at hf0 hf1 hf2
    have he0 := eF0 _ hv
    have he1 := eF1 _ hv
    have he2 := eF2 _ hv
    have hImgE : Gt36.bondiMap rε (uIn,v) = (uIn, rε (uIn,v)) := rfl
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at he2
    rw [hImgE] at he0 he1 he2
    simp only [Function.comp_apply] at t0 he0 hf0
    rw [he0, hf0] at t0
    rw [he1, hf1] at t1
    rw [he2, hf2] at t2
    exact ⟨t0.trans hCt', t1.trans hCt', t2.trans hCt'⟩

private def RegionIConclusion (n : ℕ) (c Λ : ℝ) : Prop :=
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let RIε := regionIEpsSet c Λ uIn ε
        ∃ Ω2ε rε φε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ RIε Ω2ε rε φε ∧
          HasCenterData RIε (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ RIε → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ RIε, 0 < partialV RIε rε p) ∧
          FrozenRegionIWeightedNull c Λ uIn ε C Ω2ε rε φε ∧
          WeightedBondi RIε C cε Ω2ε rε φε ∧
          (∀ v : ℝ, (uIn, v) ∈ RIε →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 RIε rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 RIε rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 RIε rε φε (uIn, v)| ≤ C_in) ∧
          NullDifferences RIε D_bg n c η ε C Ω2 r φ Ω2ε rε φε ∧
          BondiDifferences RIε D_bg n c η ε C Ω2 r φ Ω2ε rε φε ∧
          IncomingConvergence RIε D_bg uIn C_in ε r φ rε φε

/-- Assemble all estimates on the solution selected by the existence premise. -/
private theorem regionIConclusion_of_skel
    (h_P_region_i_epsilon_proposition_bondi_differences :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_bondi_differences)
    (h_P_region_i_epsilon_proposition_c_in_convergence :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c_in_convergence)
    (h_P_region_i_epsilon_proposition_c2_difference_bootstrap :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap)
    (h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv)
    (h_P_region_i_epsilon_proposition_existence_and_weighted_c3 :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (h_P_region_i_epsilon_proposition_gamma_difference :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_gamma_difference)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    RegionIConclusion n c Λ := by
  have hc0 := b0Par_c_pos n hn
  have hcn0 := b0c_sq_eq n hn
  have hcEq : c = b0c n :=
    (mul_self_inj_of_nonneg hc.le hc0.le).mp (by simpa only [pow_two] using hcn.trans hcn0.symm)
  subst c
  unfold RegionIConclusion
  obtain ⟨UBg, hUBg, HBg⟩ := frozenRegionI_background_to_skeleton n hn Λ hΛ
  obtain ⟨UGr, hUGr, HGr⟩ := frozenRegionIEps_subset_regionI (c := b0c n) hΛ
    (b0Par_c_sq_mem n hn).1.1
  obtain ⟨UT, hUT, _, HT⟩ := rr63Dc2J_uniformTube hn hΛ
  obtain ⟨USm, hUSm, HSm⟩ := frozenBackground_incomingRadius_strictMono n hn (b0c n) hcn0 Λ hΛ
  obtain ⟨UW, hUW, eW, heW, CW, hCW, HW⟩ :=
    frozenRegionI_commonWitness h_P_region_i_epsilon_proposition_existence_and_weighted_c3 n hn Λ hΛ
  obtain ⟨ηT, hηT, HBt⟩ :=
    frozenBootstrap_bounds_of_skel h_P_region_i_epsilon_proposition_c2_difference_bootstrap n hn Λ hΛ
  obtain ⟨ηP, hηP, HPt⟩ := h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv n hn Λ hΛ
  obtain ⟨ηG, hηG, HGt⟩ := h_P_region_i_epsilon_proposition_gamma_difference n hn Λ hΛ
  obtain ⟨ηB, hηB, HBt'⟩ := h_P_region_i_epsilon_proposition_bondi_differences n hn Λ hΛ
  obtain ⟨ηI, hηI, HIt⟩ := h_P_region_i_epsilon_proposition_c_in_convergence n hn Λ hΛ
  let η₀ := min ηT (min ηP (min ηG (min ηB ηI)))
  intro Cbg hCbg
  refine ⟨η₀, lt_min hηT (lt_min hηP (lt_min hηG (lt_min hηB hηI))), ?_⟩
  intro η hη
  have hηi : η < ηT ∧ η < ηP ∧ η < ηG ∧ η < ηB ∧ η < ηI := by
    simpa only [η₀, lt_min_iff] using hη.2
  obtain ⟨UBt, hUBt, eBt, heBt, CBt, hCBt, HB⟩ := HBt η ⟨hη.1, hηi.1⟩
  obtain ⟨UP, hUP, eP, heP, _, CP, hCP, HP⟩ := HPt η ⟨hη.1, hηi.2.1.le⟩
  obtain ⟨UG, hUG, eG, heG, _, CG, hCG, HG⟩ := HGt η ⟨hη.1, hηi.2.2.1.le⟩
  obtain ⟨UB, hUB, eB, heB, _, CB, hCB, HBd⟩ := HBt' η ⟨hη.1, hηi.2.2.2.1.le⟩
  obtain ⟨UI, hUI, eI, heI, _, HI⟩ := HIt η ⟨hη.1, hηi.2.2.2.2.le⟩
  let U := min (min UW (1/2)) (min UBg (min UGr (min UT (min USm (min UBt (min UP (min UG (min UB UI))))))))
  let e := min (1/16) (min eW (min eBt (min eP (min eG (min eB eI)))))
  let C := 1 + CW + CBt + CP + CG + (1 + |Λ|) * CB
  have hCScale : 0 ≤ |Λ| * CB := mul_nonneg (abs_nonneg _) hCB.le
  have hC : 0 < C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCw : CW ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCt : CBt ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCp : CP ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCg : CG ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCb : CB ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  have hCbar : |Λ| * CB ≤ C := by dsimp [C]; nlinarith only [hCW, hCBt, hCP, hCG, hCB, hCScale]
  refine ⟨U, 1, C, ?_, by norm_num, hC, ?_⟩
  · exact lt_min (lt_min hUW (by norm_num))
        (lt_min hUBg (lt_min hUGr (lt_min hUT (lt_min hUSm
          (lt_min hUBt (lt_min hUP (lt_min hUG (lt_min hUB hUI))))))))
  intro uIn hu V₀ hV₀ Ω2 r φ Ω2V rV φV hBg
  have within {X : ℝ} (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1, hu.2⟩
  have huW := within (min_le_left (min UW (1/2)) _)
  have huBg : uIn ∈ Ico (-UBg) 0 := within (by simp [U, min_le_iff])
  have huGr : uIn ∈ Ico (-UGr) 0 := within (by simp [U, min_le_iff])
  have huT : uIn ∈ Ico (-UT) 0 := within (by simp [U, min_le_iff])
  have huSm : uIn ∈ Ico (-USm) 0 := within (by simp [U, min_le_iff])
  have huBt : uIn ∈ Ico (-UBt) 0 := within (by simp [U, min_le_iff])
  have huP : uIn ∈ Ico (-UP) 0 := within (by simp [U, min_le_iff])
  have huG : uIn ∈ Ico (-UG) 0 := within (by simp [U, min_le_iff])
  have huB : uIn ∈ Ico (-UB) 0 := within (by simp [U, min_le_iff])
  have huI : uIn ∈ Ico (-UI) 0 := within (by simp [U, min_le_iff])
  have huHalf : -(1/2 : ℝ) ≤ uIn := (neg_le_neg (min_le_right UW (1/2 : ℝ))).trans huW.1
  have huIn1 : -1 < uIn := by linarith only [huHalf]
  have heIn : 0 < eps1 uIn := by
    have huAbs : 0 < |uIn| := abs_pos.mpr hu.2.ne
    have huAbsLt : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith only [huHalf]
    unfold eps1
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rwa [lt_div_iff₀ huAbs, one_mul]
  obtain ⟨V, hV, Ωb, rb, φb, hBarred, hBarredCentre, hBgTrace⟩ := HBg uIn huBg hBg
  obtain ⟨CBin, hCBin, HBs⟩ := HBd uIn huB
  obtain ⟨CIin, hCIin, HIs⟩ := HI uIn huI
  let C_in := max CBin CIin
  have he : 0 < e := lt_min (by norm_num) (lt_min heW (lt_min heBt (lt_min heP (lt_min heG (lt_min heB heI)))))
  refine ⟨min e (eps1 uIn), C_in, lt_min he heIn, hCBin.trans_le (le_max_left _ _), ?_⟩
  intro ε hε a cε E D
  have hεpos : 0 < ε := hε.1
  have hCaps : ε < 1/16 ∧ ε < eW ∧ ε < eBt ∧ ε < eP ∧ ε < eG ∧ ε < eB ∧
      ε < eI ∧ ε < eps1 uIn := by
    simpa only [e, lt_min_iff, and_assoc] using hε.2
  have epsWithin {b : ℝ} (hb : ε < b) : ε ∈ Ioo (0 : ℝ) (min b (eps1 uIn)) :=
    ⟨hε.1, lt_min hb hCaps.2.2.2.2.2.2.2⟩
  have ha : uIn < a := ((bn01_between_iff hu.2 huIn1 hε.1).mpr hCaps.2.2.2.2.2.2.2).1
  let c := b0c n
  let B := regionI c Λ uIn
  let D' := regionIEps uIn (Elem.uEps ε) c Λ ε
  have hDD : D = D' := frozenRegionIEps_eq c Λ uIn ε
  have hDDRaw : regionIEps uIn (Elem.uEps ε) (b0c n) Λ ε = D := hDD.symm
  have hDB : D ⊆ B := HGr uIn huGr ε ⟨hε.1, hCaps.1⟩
  have hBE : B ⊆ E := subset_union_left
  have hDE : D ⊆ E := hDB.trans hBE
  obtain ⟨S, hSB', hSD₀, hSC, hEC₀, hTrace, hCone, hSlope, hW⟩ :=
    HW uIn huW V hV Ωb rb φb hBarred hBarredCentre ε (epsWithin hCaps.2.1)
  have hSD : S.domainEps = D := hSD₀
  have hEC : HasCenterData D (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps := hEC₀
  have hSB : S.domain = B := hSB'.trans (frozenRegionI_eq_regionK hc0.ne' Λ uIn).symm
  have hSD' : S.domainEps = D' := hSD.trans hDD
  have hSCB : HasCenterData B (phiCenterLog c) S.OmegaSq S.radius S.phi := hSB ▸ hSC
  have hSCD' : HasCenterData D' (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps := hDD ▸ hEC
  have traceMem (v : ℝ) (hv : (a,v) ∈ D') : (a,v) ∈ D := by rwa [hDD]
  have hTrace' v (hv : (a,v) ∈ D') := hTrace v (traceMem v hv)
  have hCone' v (hv : (a,v) ∈ D') :
      Real.log (Model2.renormLapse D' S.OmegaEpsSq S.radiusEps (a,v)) -
        Real.log (garfinkleGamma cε (a,v)) =
        (1-ε)^2 * (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius (a,v)) -
          Real.log (garfinkleGamma c (a,v))) := by
    rw [show D' = D from hDD.symm]
    simpa only [lapseGamma, Model2.renormLapse] using hCone v (traceMem v hv)
  have hSol : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps := by
    simpa only [hSD] using S.solutionEps
  have hSource : IsDoubleNullSolution 3 Λ B S.OmegaSq S.radius S.phi := hSB ▸ S.solution
  have hBgSol : IsDoubleNullSolution 3 Λ E Ω2 r φ := hBg.1 3 (by norm_num)
  have hPos p (hp : p ∈ D) := (by norm_num : (0 : ℝ) < 1/4).trans_le (hSlope p hp).1
  have hBgPos : ∀ p ∈ E, 0 < partialV E r p := hBg.2.2.2.2.2.1
  have hAgree := frozenRegionI_source_eq hc0.ne' hΛ hBg
    (hSB' ▸ LocRi191.gtContU_solution_two S.solution) (hSB' ▸ hSC)
  have hBoot := HB uIn huBt V hV Ωb rb φb hBarred hBarredCentre ε
    (epsWithin hCaps.2.2.1) S hSB hSD hSCB hEC hTrace (by simpa only [hSB] using hCone)
    hPos V₀ Cbg Ω2 r φ Ω2V rV φV hBg
  have hPoint := HP uIn huP V hV Ωb rb φb hBarred hBarredCentre ε
    (epsWithin hCaps.2.2.2.1) S hSB' hSD' hSC hSCD' hTrace' hCone'
  have hGamma := HG uIn huG V hV Ωb rb φb hBarred hBarredCentre ε
    (epsWithin hCaps.2.2.2.2.1) S hSB' hSD' hSC hSCD' hTrace' hCone'
  obtain ⟨hBondi, hIncoming⟩ := HBs V hV Ωb rb φb hBarred hBarredCentre ε
    (epsWithin hCaps.2.2.2.2.2.1) S hSB' hSD' hSC hSCD' hTrace' hCone'
  have hConv := HIs V hV Ωb rb φb hBarred hBarredCentre ε
    (epsWithin hCaps.2.2.2.2.2.2.1) S hSB' hSD' hSC hSCD' hTrace' hCone'
  obtain ⟨_, _, hTubeWidth, hTube⟩ :=
    HT c ε uIn hcn0 hε.1 hCaps.1.le huT hCaps.2.2.2.2.2.2.2
  have hWidth (s : ℝ) (hs : s ∈ Icc uIn (Elem.uEps ε)) :
      s < vCurveEps c Λ ε s := by
    have hPt := hTube s hs (-(Elem.uEps ε) / 2) ⟨hTubeWidth.le, le_rfl⟩
    exact (lt_add_of_pos_right s hTubeWidth).trans_le hPt.2.2.2
  have hClosure : D ⊆ closure (interior D) := by
    rw [hDD]
    exact epsilonRegion_subset_closure_interior ha hWidth
  have hSlopeT : ∀ p ∈ B, 0 < partialV B S.radius p := by
    intro p hp
    have hR := (partialV_congr (fun q hq => (hAgree q hq).2.1) hp).trans
      (Model2.partialV_subset hBE hSource.2.1 hp
        (hBgSol.2.2.2.1.differentiableOn (by norm_num) _ (hBE hp)))
    rw [hR]
    exact hBgPos _ (hBE hp)
  obtain ⟨hi, hInv⟩ := frozenRegionI_chart hSource.2.1
    (hSource.2.2.2.1.of_le (by norm_num)) hSlopeT
  obtain ⟨hCompact, hSections⟩ := epsilonRegion_compact_slices uIn (Elem.uEps ε) c Λ ε
  have hCompactD : IsCompact D := by rw [← hDDRaw]; exact hCompact
  have hSectionsD : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected := by
    rw [← hDDRaw]
    exact hSections
  have hChart := Gt36.gt36_compact_chart hSol.2.1 hCompactD hSectionsD
    (k := 3) hSol.2.2.2.1 hPos
  have ⟨ef, eg, eh, en⟩ := frozenChart_fields hSol hPos hChart.1.injOn (hChart.2.2.2.2.of_le (by norm_num))
  have ⟨bf, bg, bh, bn⟩ := frozenChart_fields hSource hSlopeT hi hInv
  have hREq : EqOn S.radius r B := fun p hp => (hAgree p hp).2.1
  have hFEq : EqOn S.phi φ B := fun p hp => (hAgree p hp).2.2
  have hREg2 : ContDiffOn ℝ 2 r E := hBgSol.2.2.2.1.of_le (by norm_num)
  have hFEg2 : ContDiffOn ℝ 2 φ E := hBgSol.2.2.2.2.1.of_le (by norm_num)
  obtain ⟨ru, rv, _, _, _⟩ := frozenNull_derivatives hBE hSource.2.1 hBgSol.2.1 hREg2 hREq
  have fu := (frozenNull_derivatives hBE hSource.2.1 hBgSol.2.1 hFEg2 hFEq).1
  have hGEq : EqOn (lapseGamma B S.OmegaSq S.radius) (lapseGamma E Ω2 r) B := by
    intro p hp
    simp only [lapseGamma, (hAgree p hp).1, rv hp]
  have hHEq : EqOn (lapseGammaBar B S.radius) (lapseGammaBar E r) B := by
    intro p hp
    simp only [lapseGammaBar, ru hp]
  have hBgFields := Gt36.gt36_forward_regularity hBgSol hBgPos
  have hBgGamma : ContDiffOn ℝ 2 (lapseGamma E Ω2 r) E := hBgFields.2.1.of_le (by norm_num)
  have hBgBar : ContDiffOn ℝ 2 (lapseGammaBar E r) E := hBgFields.2.2.1.of_le (by norm_num)
  have hBgNull : ContDiffOn ℝ 2 (partialU E φ) E :=
    contDiffOn_partialU hBgSol.2.2.2.2.1 hBgSol.2.1
  have hBgin := HSm uIn huSm hBg
  have hz (p : ℝ × ℝ) (hp : p ∈ E) : partialV E r p ≠ 0 := (hBgPos p hp).ne'
  have hRestr {F f : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 f E) (hEq : EqOn F f B) :=
    frozenBondiDr12_eq_of_restriction hBE hSource.2.1 hBgSol.2.1 hREg2 hF hz hREq hEq
  have eF0 p (hp : p ∈ D) := ef.1 hp
  have eF1 p (hp : p ∈ D) := ef.2.1 hp
  have eF2 p (hp : p ∈ D) := ef.2.2.1 hp
  have eF3 p (hp : p ∈ D) := ef.2.2.2 hp
  have eG0 p (hp : p ∈ D) := eg.1 hp
  have eG1 p (hp : p ∈ D) := eg.2.1 hp
  have eG2 p (hp : p ∈ D) := eg.2.2.1 hp
  have eG3 p (hp : p ∈ D) := eg.2.2.2 hp
  have eH0 p (hp : p ∈ D) := eh.1 hp
  have eH2 p (hp : p ∈ D) := eh.2.2.1 hp
  have eH3 p (hp : p ∈ D) := eh.2.2.2 hp
  have eH1 p (hp : p ∈ D) := eh.2.1 hp
  have eN0 p (hp : p ∈ D) := en.1 hp
  have eN1 p (hp : p ∈ D) := en.2.1 hp
  have eN2 p (hp : p ∈ D) := en.2.2 hp
  have bF0 p (hp : p ∈ B) := (bf.1 hp).trans (hFEq hp)
  have bF1 p (hp : p ∈ B) := (bf.2.1 hp).trans ((hRestr hFEg2 hFEq).1 hp)
  have bF2 p (hp : p ∈ B) := (bf.2.2.1 hp).trans ((hRestr hFEg2 hFEq).2 hp)
  have bG0 p (hp : p ∈ B) := (bg.1 hp).trans (hGEq hp)
  have bG1 p (hp : p ∈ B) := (bg.2.1 hp).trans ((hRestr hBgGamma hGEq).1 hp)
  have bG2 p (hp : p ∈ B) := (bg.2.2.1 hp).trans ((hRestr hBgGamma hGEq).2 hp)
  have bH0 p (hp : p ∈ B) := (bh.1 hp).trans (hHEq hp)
  have bH1 p (hp : p ∈ B) := (bh.2.1 hp).trans ((hRestr hBgBar hHEq).1 hp)
  have bH2 p (hp : p ∈ B) := (bh.2.2.1 hp).trans ((hRestr hBgBar hHEq).2 hp)
  have bN0 p (hp : p ∈ B) := (bn.1 hp).trans (fu hp)
  have bN1 p (hp : p ∈ B) := (bn.2.1 hp).trans ((hRestr hBgNull fu).1 hp)
  simp only [Function.comp_apply] at eF0 eF1 eF2 eF3 eG0 eG1 eG2 eG3 eH0 eH1 eH2 eH3
  simp only [Function.comp_apply] at eN0 eN1 eN2 bF0 bF1 bF2 bG0 bG1 bG2 bH0 bH1 bH2 bN0 bN1
  have hRen (T : Set (ℝ × ℝ)) (O R : ℝ × ℝ → ℝ) :
    Model2.renormLapse T O R = lapseGamma T O R := rfl
  have hBar (T : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ) :
    Gt36.bondiGammabar T R = lapseGammaBar T R := rfl
  have hce : NCData.cEps (b0c n) ε = cε := rfl
  simp only [hDDRaw, hSB, hRen, hBar, hce] at hBondi hIncoming hConv hGamma
  have hCoord (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < |p.2| ∧ 0 < |p.1| ∧ |p.1| ≤ 1 ∧ 1 ≤ |p.1 / p.2| := by
    have hv : p.2 < 0 := hp.2.2.2.trans_lt (by
      unfold vCurve
      apply neg_neg_of_pos
      have hLa := abs_pos.mpr hΛ.ne
      have hpa := abs_pos.mpr ((hp.2.1.trans_lt (Elem.uEps_neg hε.1)).ne)
      positivity)
    have hu' : p.1 < 0 := hp.2.2.1.trans_lt hv
    refine ⟨abs_pos.mpr hv.ne, abs_pos.mpr hu'.ne, ?_, ?_⟩
    · rw [abs_of_neg hu']
      linarith only [hp.1, huHalf]
    · rw [abs_div, le_div_iff₀ (abs_pos.mpr hv.ne), one_mul, abs_of_neg hv, abs_of_neg hu']
      exact neg_le_neg hp.2.2.1
  refine ⟨S.OmegaEpsSq, S.radiusEps, S.phiEps, ha, hSol, hEC, ?_, hPos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvCone : v ∈ Icc a (vCurveEps c Λ ε a) := by
      have hv' : (a,v) ∈ D' := by rwa [← hDD]
      exact ⟨hv'.2.2.1, hv'.2.2.2⟩
    obtain ⟨_, hr, hφ⟩ := hTrace v hv
    obtain ⟨_, hrb, hφb⟩ := hBgTrace (a,v) (hDE hv)
    exact ⟨(S.radius_data v hvCone).trans (hr.trans hrb),
      (S.scalar_data v hvCone).trans (congrArg ((1-ε) * ·) (hφ.trans hφb))⟩
  · exact frozenWeightedNull_mono hCW hCw hε.1 (fun p hp => (hEC.1 p hp).1) hW
  · intro p hp
    obtain ⟨hv, hu₀, _, _⟩ := hCoord p hp
    obtain ⟨_, hj, hN, hN1, hN2, hG, hH, hU, hU1, hU2, _⟩ := hBondi p hp
    obtain ⟨hF1, hG1, _⟩ := hj 1 (by decide) (by decide)
    obtain ⟨hF2, hG2, hH2⟩ := hj 2 (by decide) (by decide)
    obtain ⟨hF3, hG3, hH3⟩ := hj 3 (by decide) (by decide)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.reduceSub]
      at hF1 hG1 hF2 hG2 hH2 hF3 hG3 hH3 hN2 hU2
    rw [eF1 p hp] at hF1
    rw [eF2 p hp] at hF2
    rw [eF3 p hp] at hF3
    rw [eG1 p hp] at hG1
    rw [eG2 p hp] at hG2
    rw [eG3 p hp] at hG3
    rw [eH2 p hp] at hH2
    rw [eH3 p hp] at hH3
    simp only [Function.comp_apply] at hG hH hU hU1 hU2
    rw [eG0 p hp] at hG
    rw [eH0 p hp] at hH
    rw [eN0 p hp] at hU
    rw [eN1 p hp] at hU1
    rw [eN2 p hp] at hU2
    exact weightedBondiAt_of_bounds hSol hClosure hp (hEC.1 p hp).1 hv hu₀ hCb hCbar
      ⟨hG1, hG2, hG3, hH, hG, hH2, hH3, hF1, hF2, hF3, hU, hU1, hU2⟩
  · intro v hv
    have hm : (uIn, S.radiusEps (uIn,v)) ∈ Gt36.bondiMap S.radiusEps '' D :=
      mem_image_of_mem _ hv
    have t0 := hIncoming _ hm 0 (by decide)
    have t1 := hIncoming _ hm 1 (by decide)
    have t2 := hIncoming _ hm 2 (by decide)
    have t3 := hIncoming _ hm 3 (by decide)
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
      at t0 t1 t2 t3
    have hImg : Gt36.bondiMap S.radiusEps (uIn,v) = (uIn, S.radiusEps (uIn,v)) := rfl
    rw [← hImg] at t0 t1 t2 t3
    simp only [Function.comp_apply] at t0
    rw [eF0 _ hv] at t0
    rw [eF1 _ hv] at t1
    rw [eF2 _ hv] at t2
    rw [eF3 _ hv] at t3
    have hCi : CBin ≤ C_in := le_max_left _ _
    exact ⟨t0.trans hCi, t1.trans hCi, t2.trans hCi, t3.trans hCi⟩
  · have hPointBounds : PointwiseBounds D n c η ε CP S.radius S.phi S.radiusEps S.phiEps := by
      rw [hDDRaw] at hPoint
      intro p hp
      obtain ⟨s0, sU, sV, _, sUV, sVV, sUU, _, r0, rU, _, rUV, rVV, rUU, _⟩ := hPoint p hp
      exact ⟨s0, sU, sV, sUV, sVV, sUU, r0, rU, rUV, rVV, rUU⟩
    exact nullDifferences_of_bounds hDB hDE hSol hSource hBgSol hPos hSlopeT
      (fun p hp => (hBg.2.1.1 p hp).1) hREq hFEq hGEq hBgGamma hCoord
      hεpos hη.1 hCP hCt hCp hCg hBoot hPointBounds hGamma
  · intro p hp
    have hpB := hDB hp
    have hr := (hBg.2.1.1 p (hDE hp)).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hγ, hbar, hradial, hn0, hn1⟩ := hBondi p hp
    obtain ⟨hγbar1, hφ1⟩ := hradial 1 (by decide) (by decide)
    obtain ⟨hγbar2, hφ2⟩ := hradial 2 (by decide) (by decide)
    have hg0 := hγ 0 (by decide)
    have hg1 := hγ 1 (by decide)
    have hg2 := hγ 2 (by decide)
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply'] at hγbar1 hγbar2 hφ1 hφ2 hg0 hg1 hg2
    simp only [Function.comp_apply] at hg0 hbar hn0 hn1
    rw [eG0 p hp, bG0 p hpB] at hg0
    rw [eG1 p hp, bG1 p hpB] at hg1
    rw [eG2 p hp, bG2 p hpB] at hg2
    rw [eH0 p hp, bH0 p hpB] at hbar
    rw [eH1 p hp, bH1 p hpB] at hγbar1
    rw [eH2 p hp, bH2 p hpB] at hγbar2
    rw [eF1 p hp, bF1 p hpB] at hφ1
    rw [eF2 p hp, bF2 p hpB] at hφ2
    rw [eN0 p hp, bN0 p hpB] at hn0
    rw [eN1 p hp, bN1 p hpB] at hn1
    rw [hREq hpB] at hbar hγbar1 hγbar2 hφ1 hφ2
    have hBounds : BondiDifferenceBounds D E n c η ε CB Ω2 r φ S.OmegaEpsSq S.radiusEps S.phiEps p :=
      ⟨hg0, hg1, hg2, hbar, hγbar1, hγbar2, hφ1, hφ2, hn0, hn1⟩
    exact bondiDifferencesAt_of_bounds hCb hεpos hr hBounds
  · exact incomingConvergence_of_chart hBE hREq hBgin hεpos (le_max_right _ _)
      eF0 eF1 eF2 bF0 bF1 bF2 hConv

section

-- These operations have real operands throughout the frozen statement.
-- Supplying those types before elaboration keeps the literal declaration within the default budget.
local macro_rules
  | `(|$a|) => `(@abs ℝ _ _ $a)
  | `($a + $b) => `(@HAdd.hAdd ℝ ℝ ℝ _ $a $b)
  | `($a - $b) => `(@HSub.hSub ℝ ℝ ℝ _ $a $b)
  | `($a * $b) => `(@HMul.hMul ℝ ℝ ℝ _ $a $b)
  | `($a / $b) => `(@HDiv.hDiv ℝ ℝ ℝ _ $a $b)
set_option autoImplicit false in
/-- Proposition 6.3 with its six audited predecessor interfaces. -/
theorem P_region_i_epsilon_proposition_of_skel
    (h_P_region_i_epsilon_proposition_bondi_differences :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_bondi_differences)
    (h_P_region_i_epsilon_proposition_c_in_convergence :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c_in_convergence)
    (h_P_region_i_epsilon_proposition_c2_difference_bootstrap :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap)
    (h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv)
    (h_P_region_i_epsilon_proposition_existence_and_weighted_c3 :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (h_P_region_i_epsilon_proposition_gamma_difference :
      CriticalCollapse.Skel.P_region_i_epsilon_proposition_gamma_difference)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let αε := alphaC cε
        let α := alphaC c
        let N : ℝ := n
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let RIε := regionIEpsSet c Λ uIn ε
        ∃ Ω2ε rε φε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ RIε Ω2ε rε φε ∧
          HasCenterData RIε (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ RIε → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ RIε, 0 < partialV RIε rε p) ∧
          -- Weighted `C³_{u,v}` estimates (Section 3 analogues at `c_ε`, `RR-F1`-corrected)
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            |γε p - γGε p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |γGε p|) ∧
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            |rε p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |p.2 - p.1|) ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤
              C * (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤ C * |p.1| ^ (2 - αε) ∧
            |partialU RIε rε p - partialU RIε garfinkleR p| ≤
              C * min (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) (rε p * |p.1|) ∧
            |rε p - garfinkleR p| ≤
              C * min (rε p ^ 3 * |p.1 / p.2| ^ (cε ^ 2)) (rε p ^ 2 * |p.1|) ∧
            (∫ v' in p.1..p.2, partialV RIε φtε (p.1, v') ^ 2) +
                (∫ u' in p.1..p.2, partialU RIε φtε (u', p.2) ^ 2) ≤
              C * (rε p * |p.1| ^ (2 - αε + αε * ((1 - cε ^ 2) / cε ^ 2))) ∧
            |Real.log (γε p) - Real.log (γGε p)| ≤ C * |p.1| ^ (2 - αε) ∧
            C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ Ω2ε p ∧ Ω2ε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
            C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ γε p ∧ γε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ (e1Exponent cε)) ∧
            |partialU RIε φtε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
            |partialV RIε φtε p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2) + |p.1| ^ (e1Exponent cε)) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialU RIε lΩε p - partialU RIε lΩGε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
            |partialV RIε Ω2ε p| ≤ C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cε ^ 2 + 1) ∧
            |partialU RIε (partialU RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cε ^ 2) ∧
            |partialV RIε (partialV RIε rε) p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2 + 1)) ∧
            |partialU RIε (partialU RIε rε) p| ≤ C * |p.1| ∧
            |φtε p| ≤
              C * min (rε p ^ 3 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
                (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
            |partialU RIε φtε p| ≤
              C * min (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
                (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
            |partialV RIε φtε p| ≤
              C * (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
            |partialU RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2 + (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * rε p * |uEps / p.2| ^ (c ^ 2 + 1) else 0) ∧
            |Ω2ε p - garfinkleOmega2 cε p| ≤
              C * (rε p * |p.1| ^ (2 * cε ^ 2 + (1 / 2 : ℝ)) *
                  |p.2| ^ (-2 * cε ^ 2 + (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * |uEps| ^ (2 - α) * |p.1 / p.2| ^ (cε ^ 2)
                  else 0) ∧
            |partialV RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε lΩε)) p -
                partialU RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialV RIε (partialV RIε lΩε) p - partialV RIε (partialV RIε lΩGε) p +
                Λ / 2| ≤
              C * |p.1 / p.2| ^ (cε ^ 2 + 1) +
                (if uEps < p.2 then
                  C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
                    rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) else 0) ∧
            |partialV RIε (partialV RIε Ω2ε) p -
                partialV RIε (partialV RIε (garfinkleOmega2 cε)) p| ≤
              C * |p.1 / p.2| ^ (2 * cε ^ 2 + (3 / 2 : ℝ)) +
                (if uEps < p.2 then
                  C * |p.1 / p.2| ^ (cε ^ 2 : ℝ) *
                    (ε * (|uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 2 : ℝ) +
                        rε p ^ (2 : ℕ) * |uEps / p.2| ^ (2 * c ^ 2 + 2 : ℝ)) +
                      |p.2| ^ (-1 : ℝ) *
                        (ε * |uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 1 : ℝ)) +
                      |p.2| ^ (-2 : ℝ) * (ε * |uEps| ^ (2 - α : ℝ)))
                else (0 : ℝ)) ∧
            |partialV RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            (p.1 < p.2 →
              |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                  (fun q => Real.sqrt (rε q) * φtε q)))) p| ≤
                C * (rε p ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2))) ∧
            |partialV RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV RIε (partialV RIε (partialV RIε lΩε)) p -
                partialV RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0)) ∧
          -- Weighted Bondi `C³` estimates (L.2536–2537)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            |bondiDr1 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr2 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr3 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
            |γBarε p| ≤ C ∧
            |bondiDr1 RIε rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |bondiDr2 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr3 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr1 RIε rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
            |bondiDr2 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
            |bondiDr3 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
            |partialU RIε φε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p| ≤
              C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
            |bondiDr2 RIε rε (partialU RIε φε) p| ≤ C * |p.1 * p.2| ^ (-(3 / 2) : ℝ)) ∧
          (∀ v : ℝ, (uIn, v) ∈ RIε →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 RIε rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 RIε rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 RIε rε φε (uIn, v)| ≤ C_in) ∧
          -- `C²_{u,v}` difference estimates (L.2517–2534)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let δφ : ℝ × ℝ → ℝ := fun q => φε q - (1 - ε) * φ q
            let δr : ℝ × ℝ → ℝ := fun q => rε q - r q
            let wL : ℝ := riDiffWeight n η p
            (∫ v' in p.1..p.2,
                (partialV RIε φε (p.1, v') - (1 - ε) * partialV D_bg φ (p.1, v')) ^ 2) +
              (∫ u' in p.1..min p.2 uEps,
                (partialU RIε φε (u', p.2) - (1 - ε) * partialU D_bg φ (u', p.2)) ^ 2) ≤
                C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
            |Real.log (γε p) -
                Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
              C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
            |partialV RIε rε p - partialV D_bg r p| ≤
              C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialU RIε rε p - partialU D_bg r p| ≤
              C * (ε * wL * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|)) ∧
            |δr p| ≤ C * (ε * wL * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|)) ∧
            |partialV RIε (partialV RIε rε) p - partialV D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
            |partialU RIε (partialV RIε rε) p - partialU D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2)) ∧
            |partialU RIε (partialU RIε rε) p - partialU D_bg (partialU D_bg r) p| ≤
              C * (ε * wL * |p.1|) ∧
            |δφ p| ≤ C * (ε * wL * min (r p * |p.1| ^ (e1Exponent c))
              (min (r p ^ 3 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialU RIε δφ p| ≤ C * (ε * wL * min (|p.1| ^ (e1Exponent c))
              (min (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialV RIε δφ p| ≤ C * (ε * wL *
              (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialU RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialV RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1))) ∧
            |partialU RIε (partialU RIε δφ) p| ≤
              C * (ε * |p.1| ^ (-2 : ℝ) * |p.1 / p.2| ^ ((1 / 2 : ℝ) + η / (10 * N))) ∧
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε γε p - partialV D_bg γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε (partialV RIε γε) p - partialV D_bg (partialV D_bg γ_bg) p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)))) ∧
          -- Bondi `C²` difference estimates (L.2538–2549)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
            |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
            |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * r p * |p.2| ^ (-1 : ℝ) *
                |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) ∧
          -- `C_in RI difference` (L.2554): equal-radius `C²` convergence on `C_in^+ ∩ ℛ^I_ε`
          (∀ v : ℝ, (uIn, v) ∈ RIε → ∃ v' : ℝ, (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v' : ℝ, (uIn, v) ∈ RIε → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 RIε rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 RIε rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) :=
  regionIConclusion_of_skel
    h_P_region_i_epsilon_proposition_bondi_differences
    h_P_region_i_epsilon_proposition_c_in_convergence
    h_P_region_i_epsilon_proposition_c2_difference_bootstrap
    h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
    h_P_region_i_epsilon_proposition_existence_and_weighted_c3
    h_P_region_i_epsilon_proposition_gamma_difference
    n hn c hc hcn Λ hΛ

end

end CriticalCollapse.Cond
