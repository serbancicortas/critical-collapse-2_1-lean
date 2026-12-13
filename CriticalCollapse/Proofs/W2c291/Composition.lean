module

public import CriticalCollapse.Proofs.W2w291.ScalarIdentity
public import CriticalCollapse.Proofs.Mgp282.H1TransportModel
public import CriticalCollapse.Proofs.Mgp282.FullBondiRegularity
public import CriticalCollapse.Proofs.Mixed204.W3vSecond

@[expose] public section

namespace CriticalCollapse.W2c291

open Set Filter Topology BondiS210 Mg155 Cont180 Mgp282 Mixed204

section LocalDerivativeAgreement

/-- Within-domain Fréchet derivative agreement on a smaller set `U₁ ⊆ U₂`
at any point of `U₁` with `UniqueDiffWithinAt ℝ U₁ q`, provided the two functions
agree on `U₁` and the ambient function is differentiable within `U₂` at `q`. -/
lemma fderivWithin_congr_subset {U₁ U₂ : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hU : U₁ ⊆ U₂) (hu₁ : UniqueDiffWithinAt ℝ U₁ q) (hq : q ∈ U₁)
    (heq : EqOn f₁ f₂ U₁) (hf₂ : DifferentiableWithinAt ℝ f₂ U₂ q) :
    fderivWithin ℝ f₁ U₁ q = fderivWithin ℝ f₂ U₂ q := by
  have hd : HasFDerivWithinAt f₁ (fderivWithin ℝ f₂ U₂ q) U₁ q :=
    (hf₂.hasFDerivWithinAt.mono hU).congr (fun _ hy => heq hy) (heq hq)
  exact hd.fderivWithin hu₁

/-- Within-domain `partialV` agreement on `U₁ ⊆ U₂` when `f₁ = f₂` on `U₁`
and `f₂` is differentiable within `U₂` at `q ∈ U₁`. -/
lemma partialV_congr_subset {U₁ U₂ : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hU : U₁ ⊆ U₂) (hu₁ : UniqueDiffWithinAt ℝ U₁ q) (hq : q ∈ U₁)
    (heq : EqOn f₁ f₂ U₁) (hf₂ : DifferentiableWithinAt ℝ f₂ U₂ q) :
    partialV U₁ f₁ q = partialV U₂ f₂ q := by
  unfold partialV
  rw [fderivWithin_congr_subset hU hu₁ hq heq hf₂]

/-- Within-domain `partialU` agreement on `U₁ ⊆ U₂` when `f₁ = f₂` on `U₁`
and `f₂` is differentiable within `U₂` at `q ∈ U₁`. -/
lemma partialU_congr_subset {U₁ U₂ : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hU : U₁ ⊆ U₂) (hu₁ : UniqueDiffWithinAt ℝ U₁ q) (hq : q ∈ U₁)
    (heq : EqOn f₁ f₂ U₁) (hf₂ : DifferentiableWithinAt ℝ f₂ U₂ q) :
    partialU U₁ f₁ q = partialU U₂ f₂ q := by
  unfold partialU
  rw [fderivWithin_congr_subset hU hu₁ hq heq hf₂]

/-- On `U₁ = bondiImage D r (P₁ \ centerLine) ⊆ U₂ = bondiImage D r (P₂ \ centerLine)`
for nondegenerate past subsets `P₁ ⊆ P₂ ⊆ D` with `UniqueDiffOn` off-centre (` `),
all `bondiPullback` fields agree on `U₁`. -/
lemma bondiPullback_congr_past {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P₁ P₂ : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hP₁₂ : P₁ ⊆ P₂) (hP₂ : P₂ ⊆ D)
    (hpast₁ : ∀ p ∈ P₁, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₁)
    (hpast₂ : ∀ p ∈ P₂, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₂)
    (hv₂ : ∀ q ∈ P₂, 0 < partialV D r q)
    (hSU₁ : UniqueDiffOn ℝ (P₁ \ centerLine))
    (hSU₂ : UniqueDiffOn ℝ (P₂ \ centerLine))
    (F : ℝ × ℝ → ℝ) :
    EqOn (BondiS210.bondiPullback D r (P₁ \ centerLine) F)
      (BondiS210.bondiPullback D r (P₂ \ centerLine) F)
      (BondiS210.bondiImage D r (P₁ \ centerLine)) := by
  have hP₁ : P₁ ⊆ D := hP₁₂.trans hP₂
  have hv₁ : ∀ q ∈ P₁, 0 < partialV D r q := fun q hq => hv₂ q (hP₁₂ hq)
  have hctx₁ := BondiS210.bondi_ctx hΛ h hSU₁ hP₁ hpast₁ hv₁
  have hctx₂ := BondiS210.bondi_ctx hΛ h hSU₂ hP₂ hpast₂ hv₂
  rintro _ ⟨p, hp, rfl⟩
  unfold BondiS210.bondiPullback
  have hp₂ : p ∈ P₂ \ centerLine := ⟨hP₁₂ hp.1, hp.2⟩
  rw [hctx₁.2.2.1.leftInvOn_invFunOn hp, hctx₂.2.2.1.leftInvOn_invFunOn hp₂]

/-- Local within-domain derivative agreement on the consumer Bondi carrier
`U₁ = bondiImage D r (P₁ \ centerLine)` relative to `U₂ = bondiImage D r (P₂ \ centerLine)`
for any nondegenerate past sets `P₁ ⊆ P₂ ⊆ D` with `UniqueDiffOn` off-centre (` `):
every field and within-domain partial derivative appearing in `W2:identity-for-psi`
on `U₁` agrees pointwise on `U₁` with its counterpart on `U₂`. -/
theorem bondi_psi_identity_fields_eqOn {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P₁ P₂ : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hP₁₂ : P₁ ⊆ P₂) (hP₂ : P₂ ⊆ D)
    (hpast₁ : ∀ p ∈ P₁, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₁)
    (hpast₂ : ∀ p ∈ P₂, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₂)
    (hv₂ : ∀ q ∈ P₂, 0 < partialV D r q)
    (hSU₁ : UniqueDiffOn ℝ (P₁ \ centerLine))
    (hSU₂ : UniqueDiffOn ℝ (P₂ \ centerLine)) :
    let S₁ := P₁ \ centerLine
    let S₂ := P₂ \ centerLine
    let U₁ := BondiS210.bondiImage D r S₁
    let U₂ := BondiS210.bondiImage D r S₂
    let X₁ := BondiS210.bondiX D r φ S₁
    let X₂ := BondiS210.bondiX D r φ S₂
    let gb₁ := BondiS210.bondiGamBar D r S₁
    let gb₂ := BondiS210.bondiGamBar D r S₂
    let gam₁ := BondiS210.bondiGam D Ω2 r S₁
    let gam₂ := BondiS210.bondiGam D Ω2 r S₂
    let ps₁ := scalarPsi X₁
    let ps₂ := scalarPsi X₂
    ∀ q ∈ U₁,
      q ∈ U₂ ∧
      gb₁ q = gb₂ q ∧
      gam₁ q = gam₂ q ∧
      X₁ q = X₂ q ∧
      ps₁ q = ps₂ q ∧
      partialV U₁ ps₁ q = partialV U₂ ps₂ q ∧
      partialV U₁ (fun t => ps₁ t ^ 2) q = partialV U₂ (fun t => ps₂ t ^ 2) q ∧
      partialV U₁ gb₁ q = partialV U₂ gb₂ q ∧
      partialV U₁ (partialV U₁ gb₁) q = partialV U₂ (partialV U₂ gb₂) q ∧
      partialU U₁ (fun t => partialV U₁ ps₁ t ^ 2) q =
        partialU U₂ (fun t => partialV U₂ ps₂ t ^ 2) q ∧
      partialV U₁ (fun t => partialV U₁ ps₁ t ^ 2) q =
        partialV U₂ (fun t => partialV U₂ ps₂ t ^ 2) q := by
  dsimp only
  set S₁ := P₁ \ centerLine
  set S₂ := P₂ \ centerLine
  set U₁ := BondiS210.bondiImage D r S₁
  set U₂ := BondiS210.bondiImage D r S₂
  set X₁ := BondiS210.bondiX D r φ S₁
  set X₂ := BondiS210.bondiX D r φ S₂
  set gb₁ := BondiS210.bondiGamBar D r S₁
  set gb₂ := BondiS210.bondiGamBar D r S₂
  set gam₁ := BondiS210.bondiGam D Ω2 r S₁
  set gam₂ := BondiS210.bondiGam D Ω2 r S₂
  set ps₁ := scalarPsi X₁
  set ps₂ := scalarPsi X₂
  have hP₁ : P₁ ⊆ D := hP₁₂.trans hP₂
  have hv₁ : ∀ q ∈ P₁, 0 < partialV D r q := fun q hq => hv₂ q (hP₁₂ hq)
  have hU₁₂ : U₁ ⊆ U₂ := image_mono (fun p hp => ⟨hP₁₂ hp.1, hp.2⟩)
  have hu₁ : UniqueDiffOn ℝ U₁ := bondiImage_uniqueDiffOn hΛ h hSU₁ hP₁ hpast₁ hv₁
  have hu₂ : UniqueDiffOn ℝ U₂ := bondiImage_uniqueDiffOn hΛ h hSU₂ hP₂ hpast₂ hv₂
  obtain ⟨⟨hφ₂, _, _⟩, ⟨hX₂, _⟩, _, _, _, _, _, _, _, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP₂ hpast₂ hv₂ hSU₂
  have hg2 : ContDiffOn ℝ 2 gb₂ U₂ := (mgPsiRegStepA_geometry hΛ h hP₂ hpast₂ hv₂ hSU₂).1
  have hgb₂_diff : DifferentiableOn ℝ gb₂ U₂ := hg2.differentiableOn (by norm_num)
  have hgbr₂_diff : DifferentiableOn ℝ (partialV U₂ gb₂) U₂ :=
    (DoubleNull.contDiffOn_partialV (n := 1) hg2 hu₂).differentiableOn (by norm_num)
  have hps₂_diff : DifferentiableOn ℝ ps₂ U₂ := fun q hq =>
    (differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))).mul (hX₂ q hq)
  have hpsr₂_diff : DifferentiableOn ℝ (partialV U₂ ps₂) U₂ :=
    (mgS7Reg_scalarJet hΛ h hf hP₂ hpast₂ hv₂ hSU₂).1.differentiableOn (by norm_num)
  have hφ_eq : EqOn (BondiS210.bondiPullback D r S₁ φ) (BondiS210.bondiPullback D r S₂ φ) U₁ :=
    bondiPullback_congr_past hΛ h hP₁₂ hP₂ hpast₁ hpast₂ hv₂ hSU₁ hSU₂ φ
  have hgb_eq : EqOn gb₁ gb₂ U₁ :=
    bondiPullback_congr_past hΛ h hP₁₂ hP₂ hpast₁ hpast₂ hv₂ hSU₁ hSU₂ (bondiGammabarB D r)
  have hgam_eq : EqOn gam₁ gam₂ U₁ :=
    bondiPullback_congr_past hΛ h hP₁₂ hP₂ hpast₁ hpast₂ hv₂ hSU₁ hSU₂ (bondiGammaB D Ω2 r)
  have hX_eq : EqOn X₁ X₂ U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq hφ_eq (hφ₂ q (hU₁₂ hq))
  have hps_eq : EqOn ps₁ ps₂ U₁ := fun q hq => by
    unfold ps₁ ps₂ scalarPsi
    rw [hX_eq hq]
  have hpsr_eq : EqOn (partialV U₁ ps₁) (partialV U₂ ps₂) U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq hps_eq (hps₂_diff q (hU₁₂ hq))
  have hps2r_eq : EqOn (partialV U₁ (fun t => ps₁ t ^ 2))
      (partialV U₂ (fun t => ps₂ t ^ 2)) U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq (fun t ht => by rw [hps_eq ht])
      ((hps₂_diff q (hU₁₂ hq)).pow 2)
  have hgbr_eq : EqOn (partialV U₁ gb₁) (partialV U₂ gb₂) U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq hgb_eq (hgb₂_diff q (hU₁₂ hq))
  have hgbrr_eq : EqOn (partialV U₁ (partialV U₁ gb₁))
      (partialV U₂ (partialV U₂ gb₂)) U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq hgbr_eq (hgbr₂_diff q (hU₁₂ hq))
  have hpsru_eq : EqOn (partialU U₁ (fun t => partialV U₁ ps₁ t ^ 2))
      (partialU U₂ (fun t => partialV U₂ ps₂ t ^ 2)) U₁ := fun q hq =>
    partialU_congr_subset hU₁₂ (hu₁ q hq) hq (fun t ht => by rw [hpsr_eq ht])
      ((hpsr₂_diff q (hU₁₂ hq)).pow 2)
  have hpsrv_eq : EqOn (partialV U₁ (fun t => partialV U₁ ps₁ t ^ 2))
      (partialV U₂ (fun t => partialV U₂ ps₂ t ^ 2)) U₁ := fun q hq =>
    partialV_congr_subset hU₁₂ (hu₁ q hq) hq (fun t ht => by rw [hpsr_eq ht])
      ((hpsr₂_diff q (hU₁₂ hq)).pow 2)
  intro q hq
  exact ⟨hU₁₂ hq, hgb_eq hq, hgam_eq hq, hX_eq hq, hps_eq hq,
    hpsr_eq hq, hps2r_eq hq, hgbr_eq hq, hgbrr_eq hq, hpsru_eq hq, hpsrv_eq hq⟩

end LocalDerivativeAgreement

section ConsumerCompositions

/-- Transfer the `W2:identity-for-psi` pointwise identity from `P₂ \ centerLine`
to any nondegenerate past subset `P₁ ⊆ P₂` with `UniqueDiffOn ℝ (P₁ \ centerLine)`. -/
lemma w2IdentityForPsi_mono_past {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P₁ P₂ : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hP₁₂ : P₁ ⊆ P₂) (hP₂ : P₂ ⊆ D)
    (hpast₁ : ∀ p ∈ P₁, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₁)
    (hpast₂ : ∀ p ∈ P₂, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P₂)
    (hv₂ : ∀ q ∈ P₂, 0 < partialV D r q)
    (hSU₁ : UniqueDiffOn ℝ (P₁ \ centerLine))
    (hSU₂ : UniqueDiffOn ℝ (P₂ \ centerLine))
    (hid₂ :
      let U₂ := BondiS210.bondiImage D r (P₂ \ centerLine)
      let X₂ := BondiS210.bondiX D r φ (P₂ \ centerLine)
      let gb₂ := BondiS210.bondiGamBar D r (P₂ \ centerLine)
      let gam₂ := BondiS210.bondiGam D Ω2 r (P₂ \ centerLine)
      let ps₂ := scalarPsi X₂
      ∀ q ∈ U₂,
        ((partialU U₂ (fun t => partialV U₂ ps₂ t ^ 2) q -
          gb₂ q / 2 * partialV U₂ (fun t => partialV U₂ ps₂ t ^ 2) q) +
          gb₂ q / q.2 * partialV U₂ ps₂ q ^ 2 -
          3 * gb₂ q / (8 * q.2 ^ 2) * partialV U₂ (fun t => ps₂ t ^ 2) q -
          2 * partialV U₂ gb₂ q * partialV U₂ ps₂ q ^ 2 +
          ps₂ q * partialV U₂ ps₂ q *
            (partialV U₂ gb₂ q / q.2 - partialV U₂ (partialV U₂ gb₂) q) = 0) ∧
        (partialV U₂ gb₂ q / q.2 - partialV U₂ (partialV U₂ gb₂) q =
          -|Λ| * gam₂ q * ps₂ q ^ 2 / q.2)) :
    let U₁ := BondiS210.bondiImage D r (P₁ \ centerLine)
    let X₁ := BondiS210.bondiX D r φ (P₁ \ centerLine)
    let gb₁ := BondiS210.bondiGamBar D r (P₁ \ centerLine)
    let gam₁ := BondiS210.bondiGam D Ω2 r (P₁ \ centerLine)
    let ps₁ := scalarPsi X₁
    ∀ q ∈ U₁,
      ((partialU U₁ (fun t => partialV U₁ ps₁ t ^ 2) q -
        gb₁ q / 2 * partialV U₁ (fun t => partialV U₁ ps₁ t ^ 2) q) +
        gb₁ q / q.2 * partialV U₁ ps₁ q ^ 2 -
        3 * gb₁ q / (8 * q.2 ^ 2) * partialV U₁ (fun t => ps₁ t ^ 2) q -
        2 * partialV U₁ gb₁ q * partialV U₁ ps₁ q ^ 2 +
        ps₁ q * partialV U₁ ps₁ q *
          (partialV U₁ gb₁ q / q.2 - partialV U₁ (partialV U₁ gb₁) q) = 0) ∧
      (partialV U₁ gb₁ q / q.2 - partialV U₁ (partialV U₁ gb₁) q =
        -|Λ| * gam₁ q * ps₁ q ^ 2 / q.2) := by
  have hagree := bondi_psi_identity_fields_eqOn hΛ h hf hP₁₂ hP₂ hpast₁ hpast₂ hv₂ hSU₁ hSU₂
  dsimp only at hagree hid₂ ⊢
  intro q hq
  obtain ⟨hq₂, hgb, hgam, _, hps, hpsr, hps2r, hgbr, hgbrr, hpsru, hpsrv⟩ := hagree q hq
  have hidq := hid₂ q hq₂
  rw [hgb, hgam, hps, hpsr, hps2r, hgbr, hgbrr, hpsru, hpsrv]
  exact hidq

/-- Graph node `W2:identity-for-psi`: local within-domain derivative agreement between
any consumer past set `P ⊆ D` (` `: `UniqueDiffOn ℝ (P \ centerLine)`) and
`W2w291.w2IdentityForPsi_positiveBondiRegion`'s carrier `positiveBondiRegion D r \ centerLine`. -/
theorem bondi_psi_identity_fields_eqOn_positiveBondiRegion {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let P₀ := Gt36P.Chart.positiveBondiRegion D r
    let S := P \ centerLine
    let S₀ := P₀ \ centerLine
    let U := BondiS210.bondiImage D r S
    let U₀ := BondiS210.bondiImage D r S₀
    let X := BondiS210.bondiX D r φ S
    let X₀ := BondiS210.bondiX D r φ S₀
    let gb := BondiS210.bondiGamBar D r S
    let gb₀ := BondiS210.bondiGamBar D r S₀
    let gam := BondiS210.bondiGam D Ω2 r S
    let gam₀ := BondiS210.bondiGam D Ω2 r S₀
    let ps := scalarPsi X
    let ps₀ := scalarPsi X₀
    ∀ q ∈ U,
      q ∈ U₀ ∧
      gb q = gb₀ q ∧
      gam q = gam₀ q ∧
      X q = X₀ q ∧
      ps q = ps₀ q ∧
      partialV U ps q = partialV U₀ ps₀ q ∧
      partialV U (fun t => ps t ^ 2) q = partialV U₀ (fun t => ps₀ t ^ 2) q ∧
      partialV U gb q = partialV U₀ gb₀ q ∧
      partialV U (partialV U gb) q = partialV U₀ (partialV U₀ gb₀) q ∧
      partialU U (fun t => partialV U ps t ^ 2) q =
        partialU U₀ (fun t => partialV U₀ ps₀ t ^ 2) q ∧
      partialV U (fun t => partialV U ps t ^ 2) q =
        partialV U₀ (fun t => partialV U₀ ps₀ t ^ 2) q :=
  bondi_psi_identity_fields_eqOn hΛ h hf
    (fun q hq => show q ∈ Gt36P.Chart.positiveBondiRegion D r from ⟨hP hq, hv q hq⟩)
    (fun _ hq => hq.1) hpast (W2w291.positiveBondiRegion_isPast hΛ h)
    (fun _ hq => hq.2) hSU (W2w291.positiveBondiRegion_uniqueDiffOn_diff_centerLine h)

/-- Graph node `W2:identity-for-psi`: under `hvD : ∀ q ∈ D, 0 < partialV D r q`,
local within-domain derivative agreement between any consumer past set `P ⊆ D`
(` `: `UniqueDiffOn ℝ (P \ centerLine)`) and `W2w291.w2IdentityForPsi_source`'s
positive-radius carrier `S_D := (p ∈ D, 0 < r p) = D \ centerLine`. -/
theorem bondi_psi_identity_fields_eqOn_source {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hvD : ∀ q ∈ D, 0 < partialV D r q)
    (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let S := P \ centerLine
    let Ssrc := {p ∈ D | 0 < r p}
    let U := BondiS210.bondiImage D r S
    let Usrc := BondiS210.bondiImage D r Ssrc
    let X := BondiS210.bondiX D r φ S
    let Xsrc := BondiS210.bondiX D r φ Ssrc
    let gb := BondiS210.bondiGamBar D r S
    let gbsrc := BondiS210.bondiGamBar D r Ssrc
    let gam := BondiS210.bondiGam D Ω2 r S
    let gamsrc := BondiS210.bondiGam D Ω2 r Ssrc
    let ps := scalarPsi X
    let pssrc := scalarPsi Xsrc
    ∀ q ∈ U,
      q ∈ Usrc ∧
      gb q = gbsrc q ∧
      gam q = gamsrc q ∧
      X q = Xsrc q ∧
      ps q = pssrc q ∧
      partialV U ps q = partialV Usrc pssrc q ∧
      partialV U (fun t => ps t ^ 2) q = partialV Usrc (fun t => pssrc t ^ 2) q ∧
      partialV U gb q = partialV Usrc gbsrc q ∧
      partialV U (partialV U gb) q = partialV Usrc (partialV Usrc gbsrc) q ∧
      partialU U (fun t => partialV U ps t ^ 2) q =
        partialU Usrc (fun t => partialV Usrc pssrc t ^ 2) q ∧
      partialV U (fun t => partialV U ps t ^ 2) q =
        partialV Usrc (fun t => partialV Usrc pssrc t ^ 2) q := by
  dsimp only
  have hEq : {p ∈ D | 0 < r p} = D \ centerLine := W2w291.posRadius_eq_diff_centerLine h
  have hagree := bondi_psi_identity_fields_eqOn hΛ h hf hP Subset.rfl hpast h.2.2.2.1 hvD hSU
    (W2w291.uniqueDiffOn_diff_centerLine h)
  dsimp only at hagree
  rw [hEq]
  exact hagree

/-- Graph node `W2:identity-for-psi` (`wcc.tex#identity-for-psi@L1058-L1063`,
; ` ` consumer-facing composition):
derives the exact `P`-scoped identity used by graph consumers (`MG-H1#transport`,
`MG-H1-IMP#weighted-energy`, and `MG-S7-REG`) directly from
`W2w291.w2IdentityForPsi_positiveBondiRegion` via the local within-domain
derivative agreement on `bondiImage D r (P \ centerLine)`. -/
theorem w2IdentityForPsi_of_positiveBondiRegion {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := BondiS210.bondiImage D r (P \ centerLine)
    let X := BondiS210.bondiX D r φ (P \ centerLine)
    let gb := BondiS210.bondiGamBar D r (P \ centerLine)
    let gam := BondiS210.bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) :=
  w2IdentityForPsi_mono_past hΛ h hf
    (fun q hq => show q ∈ Gt36P.Chart.positiveBondiRegion D r from ⟨hP hq, hv q hq⟩)
    (fun _ hq => hq.1) hpast (W2w291.positiveBondiRegion_isPast hΛ h)
    (fun _ hq => hq.2) hSU (W2w291.positiveBondiRegion_uniqueDiffOn_diff_centerLine h)
    (W2w291.w2IdentityForPsi_positiveBondiRegion hΛ h hf)

/-- Graph node `W2:identity-for-psi` (`wcc.tex#identity-for-psi@L1058-L1063`,
; ` ` consumer-facing composition):
under `hvD : ∀ q ∈ D, 0 < partialV D r q`, derives the `P`-scoped consumer identity
directly from the source-point root export `W2w291.w2IdentityForPsi_source`
via `W2w291.posRadius_eq_diff_centerLine` and within-domain derivative agreement. -/
theorem w2IdentityForPsi_of_source {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hvD : ∀ q ∈ D, 0 < partialV D r q)
    (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := BondiS210.bondiImage D r (P \ centerLine)
    let X := BondiS210.bondiX D r φ (P \ centerLine)
    let gb := BondiS210.bondiGamBar D r (P \ centerLine)
    let gam := BondiS210.bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) := by
  have hEq : {p ∈ D | 0 < r p} = D \ centerLine := W2w291.posRadius_eq_diff_centerLine h
  have hsrc := W2w291.w2IdentityForPsi_source hΛ h hf hvD
  dsimp only at hsrc
  have hidD :
      let UD := BondiS210.bondiImage D r (D \ centerLine)
      let XD := BondiS210.bondiX D r φ (D \ centerLine)
      let gbD := BondiS210.bondiGamBar D r (D \ centerLine)
      let gamD := BondiS210.bondiGam D Ω2 r (D \ centerLine)
      let psD := scalarPsi XD
      ∀ q ∈ UD,
        ((partialU UD (fun t => partialV UD psD t ^ 2) q -
          gbD q / 2 * partialV UD (fun t => partialV UD psD t ^ 2) q) +
          gbD q / q.2 * partialV UD psD q ^ 2 -
          3 * gbD q / (8 * q.2 ^ 2) * partialV UD (fun t => psD t ^ 2) q -
          2 * partialV UD gbD q * partialV UD psD q ^ 2 +
          psD q * partialV UD psD q *
            (partialV UD gbD q / q.2 - partialV UD (partialV UD gbD) q) = 0) ∧
        (partialV UD gbD q / q.2 - partialV UD (partialV UD gbD) q =
          -|Λ| * gamD q * psD q ^ 2 / q.2) := by
    dsimp only
    rintro _ ⟨p, hp, rfl⟩
    have hrp : 0 < r p := (hEq.symm ▸ hp).2
    have hq := (hsrc p hp.1 hrp).2
    rw [hEq] at hq
    exact hq
  exact w2IdentityForPsi_mono_past hΛ h hf hP Subset.rfl hpast h.2.2.2.1 hvD hSU
    (W2w291.uniqueDiffOn_diff_centerLine h) hidD

/-- Graph node `W2:identity-for-psi`: consumer-facing specialization to the
`deltaP a \ centerLine` carrier used by `Mgh1290/Transport.lean` (`MG-H1#transport`),
proved from `W2w291.w2IdentityForPsi_positiveBondiRegion` via
`w2IdentityForPsi_of_positiveBondiRegion`. -/
theorem w2IdentityForPsi_deltaP_offCentre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let Uoff := BondiS210.bondiImage D r (deltaP a \ centerLine)
    let Xoff := BondiS210.bondiX D r φ (deltaP a \ centerLine)
    let gboff := BondiS210.bondiGamBar D r (deltaP a \ centerLine)
    let gamoff := BondiS210.bondiGam D Ω2 r (deltaP a \ centerLine)
    let psoff := scalarPsi Xoff
    ∀ q ∈ Uoff,
      ((partialU Uoff (fun t => partialV Uoff psoff t ^ 2) q -
        gboff q / 2 * partialV Uoff (fun t => partialV Uoff psoff t ^ 2) q) +
        gboff q / q.2 * partialV Uoff psoff q ^ 2 -
        3 * gboff q / (8 * q.2 ^ 2) * partialV Uoff (fun t => psoff t ^ 2) q -
        2 * partialV Uoff gboff q * partialV Uoff psoff q ^ 2 +
        psoff q * partialV Uoff psoff q *
          (partialV Uoff gboff q / q.2 - partialV Uoff (partialV Uoff gboff) q) = 0) ∧
      (partialV Uoff gboff q / q.2 - partialV Uoff (partialV Uoff gboff) q =
        -|Λ| * gamoff q * psoff q ^ 2 / q.2) := by
  have hpast : ∀ p ∈ deltaP a, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ deltaP a := by
    intro p hp q hq hq1 hq2
    rw [mem_deltaP_iff] at hp ⊢
    exact ⟨hq.1, hq.2.1, hq2.trans hp.2.2.1, hq1.trans_lt hp.2.2.2⟩
  exact w2IdentityForPsi_of_positiveBondiRegion hΛ h hf hDp hpast hv
    (Mixed204.deltaT_uniqueDiffOn ha)

/-- Graph node `W2:identity-for-psi`: consumer-facing specialization on the full
Bondi domain `U = Cont180.bondiImage D r a` at positive radius `0 < q.2`, using the
`Cont180`/`Mgv242` fields directly (`Mgh1290/Transport.lean`, `MG-H1#transport`,
and `MG-H1-IMP#weighted-energy`), proved from `w2IdentityForPsi_deltaP_offCentre`
via local within-domain derivative agreement on `Uoff = U ∩ (r > 0)`. -/
theorem w2IdentityForPsi_deltaP {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let U := Cont180.bondiImage D r a
    let gb := Cont180.bondiGamBar D r a
    let gam := Cont180.bondiGam D Ω2 r a
    let ps := Mgv242.bondiPsi D r φ a
    ∀ q ∈ U, 0 < q.2 →
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) := by
  dsimp only
  let S := deltaP a \ centerLine
  let Uoff := BondiS210.bondiImage D r S
  let U := Cont180.bondiImage D r a
  let Xoff := BondiS210.bondiX D r φ S
  let gboff := BondiS210.bondiGamBar D r S
  let gamoff := BondiS210.bondiGam D Ω2 r S
  let psoff := scalarPsi Xoff
  let X := Cont180.bondiX D r φ a
  let gb := Cont180.bondiGamBar D r a
  let gam := Cont180.bondiGam D Ω2 r a
  let ps := Mgv242.bondiPsi D r φ a
  have hpast : ∀ p ∈ deltaP a, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ deltaP a := by
    intro p hp q hq hq1 hq2
    rw [mem_deltaP_iff] at hp ⊢
    exact ⟨hq.1, hq.2.1, hq2.trans hp.2.2.1, hq1.trans_lt hp.2.2.2⟩
  have hUeq_set : Uoff = U ∩ {q : ℝ × ℝ | 0 < q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hz := h.2.2.2.2.2.2.1 p (hDp hp.1)
      exact ⟨⟨p, hp.1, rfl⟩, lt_of_le_of_ne hz.1 (fun h0 => hp.2 (hz.2.mp h0.symm))⟩
    · rintro ⟨⟨p, hp, rfl⟩, hq0⟩
      have hpnot : p ∉ centerLine := fun hmem =>
        hq0.ne' ((h.2.2.2.2.2.2.1 p (hDp hp)).2.mpr hmem)
      exact ⟨p, ⟨hp, hpnot⟩, rfl⟩
  have hUnhds : ∀ {q : ℝ × ℝ}, q ∈ Uoff → Uoff =ᶠ[𝓝 q] U := by
    intro q hq
    have hq' := hq
    rw [hUeq_set] at hq' ⊢
    exact Filter.inter_eventuallyEqSet_left.mpr
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds hq'.2)
        (fun _ hx _ => hx))
  have hctx := BondiS210.bondi_ctx hΛ h (Mixed204.deltaT_uniqueDiffOn ha) hDp hpast hv
  have hctx0 := Cont180.bondi_ctx hΛ h ha hDp hv
  have hpb_eq : ∀ F : ℝ × ℝ → ℝ,
      EqOn (BondiS210.bondiPullback D r S F) (Cont180.bondiPullback D r a F) Uoff := by
    rintro F _ ⟨p, hp, rfl⟩
    unfold BondiS210.bondiPullback Cont180.bondiPullback
    rw [hctx.2.2.1.leftInvOn_invFunOn hp, hctx0.2.2.1.leftInvOn_invFunOn hp.1]
  have hf_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q : ℝ × ℝ}, q ∈ Uoff →
      fderivWithin ℝ f Uoff q = fderivWithin ℝ g U q := by
    intro f g hfg q hq
    have hfg' : f =ᶠ[𝓝[Uoff] q] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq), fderivWithin_congr_set (hUnhds hq)]
  have hX_eq : EqOn Xoff X Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (hf_eq (hpb_eq φ) hq)
  have hgb_eq : EqOn gboff gb Uoff := hpb_eq (bondiGammabarB D r)
  have hgam_eq : EqOn gamoff gam Uoff := hpb_eq (bondiGammaB D Ω2 r)
  have hps_eq : EqOn psoff ps Uoff := fun q hq => by
    change q.2 ^ (3 / 2 : ℝ) * Xoff q = q.2 ^ (3 / 2 : ℝ) * X q
    rw [hX_eq hq]
  have hgbr_eq : EqOn (partialV Uoff gboff) (partialV U gb) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (hf_eq hgb_eq hq)
  have hgbrr_eq : EqOn (partialV Uoff (partialV Uoff gboff))
      (partialV U (partialV U gb)) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (hf_eq hgbr_eq hq)
  have hpsr_eq : EqOn (partialV Uoff psoff) (partialV U ps) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (hf_eq hps_eq hq)
  have hps2r_eq : EqOn (partialV Uoff (fun t => psoff t ^ 2))
      (partialV U (fun t => ps t ^ 2)) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
      (hf_eq (fun t ht => by rw [hps_eq ht]) hq)
  have hpsru_eq : EqOn (partialU Uoff (fun t => partialV Uoff psoff t ^ 2))
      (partialU U (fun t => partialV U ps t ^ 2)) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0))
      (hf_eq (fun t ht => by rw [hpsr_eq ht]) hq)
  have hpsrv_eq : EqOn (partialV Uoff (fun t => partialV Uoff psoff t ^ 2))
      (partialV U (fun t => partialV U ps t ^ 2)) Uoff := fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
      (hf_eq (fun t ht => by rw [hpsr_eq ht]) hq)
  have hid_off := w2IdentityForPsi_deltaP_offCentre hΛ h hf ha hDp hv
  dsimp only at hid_off
  intro q hqU hq0
  have hqoff : q ∈ Uoff := by
    rw [hUeq_set]
    exact ⟨hqU, hq0⟩
  have hidq := hid_off q hqoff
  change ((partialU Uoff (fun t => partialV Uoff psoff t ^ 2) q -
        gboff q / 2 * partialV Uoff (fun t => partialV Uoff psoff t ^ 2) q) +
        gboff q / q.2 * partialV Uoff psoff q ^ 2 -
        3 * gboff q / (8 * q.2 ^ 2) * partialV Uoff (fun t => psoff t ^ 2) q -
        2 * partialV Uoff gboff q * partialV Uoff psoff q ^ 2 +
        psoff q * partialV Uoff psoff q *
          (partialV Uoff gboff q / q.2 - partialV Uoff (partialV Uoff gboff) q) = 0) ∧
      (partialV Uoff gboff q / q.2 - partialV Uoff (partialV Uoff gboff) q =
        -|Λ| * gamoff q * psoff q ^ 2 / q.2) at hidq
  rw [hgb_eq hqoff, hgam_eq hqoff, hps_eq hqoff, hpsr_eq hqoff, hps2r_eq hqoff,
    hgbr_eq hqoff, hgbrr_eq hqoff, hpsru_eq hqoff, hpsrv_eq hqoff] at hidq
  exact hidq

/-- Graph node `MG-H1#transport`, Step 1:
consumer-facing version of `Mgp282.mgH1Transport_modelProduct` that consumes
`W2w291.w2IdentityForPsi_positiveBondiRegion` via `w2IdentityForPsi_of_positiveBondiRegion`. -/
theorem mgH1Transport_modelProduct_from_W2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := BondiS210.bondiImage D r (P \ centerLine)
    let X := BondiS210.bondiX D r φ (P \ centerLine)
    let gb := BondiS210.bondiGamBar D r (P \ centerLine)
    let ps := scalarPsi X
    ∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ} {v : ℝ → ℝ} {s : ℝ}, s ∈ I →
      MapsTo χ I U →
      HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s →
      HasDerivWithinAt v (-(1 / 2) * partialV U gb (χ s) * v s) I s →
      HasDerivWithinAt (fun t => partialV U ps (χ t) ^ 2 * v t)
        (v s * (-gb (χ s) / (χ s).2 * partialV U ps (χ s) ^ 2 +
          3 * gb (χ s) / (8 * (χ s).2 ^ 2) * partialV U (fun q => ps q ^ 2) (χ s) +
          3 / 2 * partialV U gb (χ s) * partialV U ps (χ s) ^ 2 +
          ps (χ s) * partialV U ps (χ s) *
            (partialV U (partialV U gb) (χ s) - partialV U gb (χ s) / (χ s).2))) I s := by
  dsimp only
  let U := BondiS210.bondiImage D r (P \ centerLine)
  let X := BondiS210.bondiX D r φ (P \ centerLine)
  let gb := BondiS210.bondiGamBar D r (P \ centerLine)
  let ps := scalarPsi X
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hjet := (mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU).1
  intro I χ v s hs hmap hχ hvd
  have hq := hmap hs
  have hg := hjet.differentiableOn (by norm_num) (χ s) hq
  have hd := generator_energy_product hg hχ hmap hvd
  have he := (w2IdentityForPsi_of_positiveBondiRegion hΛ h hf hP hpast hv hSU (χ s) hq).1
  rw [DoubleNull.partialU_sq (hu (χ s) hq) hg,
    DoubleNull.partialV_sq (hu (χ s) hq) hg] at he
  convert hd using 1
  have hmul := congrArg (fun x : ℝ => v s * x) he
  linear_combination -hmul

/-- Graph node `MG-H1-IMP#weighted-energy`:
weighted `r^(-ρ)` ψ identity on `U = bondiImage D r (P \ centerLine)` derived
directly from `W2w291.w2IdentityForPsi_positiveBondiRegion` via
`w2IdentityForPsi_of_positiveBondiRegion`. -/
theorem w2IdentityForPsi_weighted {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := BondiS210.bondiImage D r (P \ centerLine)
    let X := BondiS210.bondiX D r φ (P \ centerLine)
    let gb := BondiS210.bondiGamBar D r (P \ centerLine)
    let gam := BondiS210.bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      (partialU U (fun t => t.2 ^ (-ρ) * partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => t.2 ^ (-ρ) * partialV U ps t ^ 2) q) +
        (1 - ρ / 2) * (gb q / q.2 ^ (1 + ρ)) * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ (2 + ρ)) * partialV U (fun t => ps t ^ 2) q -
        2 * q.2 ^ (-ρ) * partialV U gb q * partialV U ps q ^ 2 +
        q.2 ^ (-ρ) * ps q * partialV U ps q *
          (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0 ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q =
        -|Λ| * gam q * ps q ^ 2 / q.2) := by
  dsimp only
  let U := BondiS210.bondiImage D r (P \ centerLine)
  let X := BondiS210.bondiX D r φ (P \ centerLine)
  let gb := BondiS210.bondiGamBar D r (P \ centerLine)
  let gam := BondiS210.bondiGam D Ω2 r (P \ centerLine)
  let ps := scalarPsi X
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hjet := (mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU).1
  have hid := w2IdentityForPsi_of_positiveBondiRegion hΛ h hf hP hpast hv hSU
  dsimp only at hid
  intro q hq
  have hrpos : 0 < q.2 := by
    obtain ⟨p, hp, rfl⟩ := hq
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  have hr0 : q.2 ≠ 0 := hrpos.ne'
  have hwt : DifferentiableWithinAt ℝ (fun t : ℝ × ℝ => t.2 ^ (-ρ)) U q :=
    differentiableWithinAt_snd.rpow_const (Or.inl hr0)
  have hps2 : DifferentiableWithinAt ℝ (fun t : ℝ × ℝ => partialV U ps t ^ 2) U q :=
    (hjet.differentiableOn (by norm_num) q hq).pow 2
  have hwt_u : partialU U (fun t : ℝ × ℝ => t.2 ^ (-ρ)) q = 0 := by
    have hcomp := partialU_comp_real (h := fun x : ℝ => x ^ (-ρ)) (hu q hq)
      (Real.hasDerivAt_rpow_const (Or.inl hr0)) differentiableWithinAt_snd
    rw [radial_partialU (hu q hq), mul_zero] at hcomp
    exact hcomp
  have hwt_v : partialV U (fun t : ℝ × ℝ => t.2 ^ (-ρ)) q = -ρ * q.2 ^ (-ρ - 1) := by
    have hcomp := partialV_comp_real (h := fun x : ℝ => x ^ (-ρ)) (hu q hq)
      (Real.hasDerivAt_rpow_const (Or.inl hr0)) differentiableWithinAt_snd
    rw [radial_partialV (hu q hq), mul_one] at hcomp
    exact hcomp
  have hdu := DoubleNull.partialU_mul (hu q hq) hwt hps2
  have hdv := DoubleNull.partialV_mul (hu q hq) hwt hps2
  rw [hwt_u, zero_mul, zero_add] at hdu
  rw [hwt_v] at hdv
  have hpow1 : q.2 ^ (-ρ - 1) = q.2 ^ (-ρ) / q.2 := by
    rw [sub_eq_add_neg, Real.rpow_add hrpos, Real.rpow_neg_one, div_eq_mul_inv]
  have hpow2 : q.2 ^ (-ρ) / q.2 = (q.2 ^ (1 + ρ))⁻¹ := by
    rw [add_comm, Real.rpow_add hrpos, Real.rpow_one, Real.rpow_neg hrpos.le, inv_eq_one_div,
      div_div, mul_comm, one_div]
  have hpow3 : q.2 ^ (-ρ) / q.2 ^ 2 = (q.2 ^ (2 + ρ))⁻¹ := by
    rw [add_comm (2 : ℝ) ρ, Real.rpow_add hrpos, Real.rpow_two, Real.rpow_neg hrpos.le,
      inv_eq_one_div, div_div, mul_comm, one_div]
  obtain ⟨hid1, hid2⟩ := hid q hq
  refine ⟨?_, hid2⟩
  rw [hdu, hdv, hpow1]
  have hscaled := congrArg (fun x : ℝ => q.2 ^ (-ρ) * x) hid1
  simp only [mul_zero] at hscaled
  calc
    (q.2 ^ (-ρ) * partialU U (fun t => partialV U ps t ^ 2) q -
      gb q / 2 * (-ρ * (q.2 ^ (-ρ) / q.2) * partialV U ps q ^ 2 +
        q.2 ^ (-ρ) * partialV U (fun t => partialV U ps t ^ 2) q)) +
      (1 - ρ / 2) * (gb q / q.2 ^ (1 + ρ)) * partialV U ps q ^ 2 -
      3 * gb q / (8 * q.2 ^ (2 + ρ)) * partialV U (fun t => ps t ^ 2) q -
      2 * q.2 ^ (-ρ) * partialV U gb q * partialV U ps q ^ 2 +
      q.2 ^ (-ρ) * ps q * partialV U ps q *
        (partialV U gb q / q.2 - partialV U (partialV U gb) q)
      = (q.2 ^ (-ρ) * (partialU U (fun t => partialV U ps t ^ 2) q -
          gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
          gb q * (q.2 ^ (-ρ) / q.2) * partialV U ps q ^ 2 -
          3 * gb q / 8 * (q.2 ^ (-ρ) / q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
          2 * q.2 ^ (-ρ) * partialV U gb q * partialV U ps q ^ 2 +
          q.2 ^ (-ρ) * ps q * partialV U ps q *
            (partialV U gb q / q.2 - partialV U (partialV U gb) q)) := by
          rw [hpow2, hpow3]
          ring
    _ = q.2 ^ (-ρ) * ((partialU U (fun t => partialV U ps t ^ 2) q -
          gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
          gb q / q.2 * partialV U ps q ^ 2 -
          3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
          2 * partialV U gb q * partialV U ps q ^ 2 +
          ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q)) := by
          ring
    _ = 0 := hscaled

end ConsumerCompositions

end CriticalCollapse.W2c291
