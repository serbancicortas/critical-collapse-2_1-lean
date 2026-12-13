module

public import CriticalCollapse.Proofs.Mgp282.TimeLabels

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628): the differential
of inverse time normalization is `(x,y) ↦ (x/u_B',y)` on its whole domain. -/
lemma timeLabel_inverse_differential {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine))
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) (x y : ℝ) :
    fderivWithin ℝ (timeLabelInverse D P r) (timeLabelMap D r '' (P \ centerLine))
      (timeLabelMap D r p) (x,y) = (x / bondiC D r p, y) := by
  let S := P \ centerLine
  let V := timeLabelMap D r '' S
  obtain ⟨hb, hl, -, -, -, hi⟩ := timeLabel_regular hΛ h hP hpast hv
  obtain ⟨-, -, -, -, hcd, -, -⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hm : MapsTo Prod.fst S {t : ℝ | (t,t) ∈ P} :=
    fun p hp => diagonal_mem h hP hpast hp.1
  have hd : HasFDerivWithinAt (timeLabelMap D r)
      (((bondiC D r p) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) S p :=
    ((hcd p hp).1.comp_hasFDerivWithinAt p
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := S)) hm).prodMk
        (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p) (s := S))
  have hdback := (hi.differentiableOn (by norm_num) _ (hb.mapsTo hp)).hasFDerivWithinAt
  have hcomp := hdback.comp p hd hb.mapsTo
  have heq : EqOn id (timeLabelInverse D P r ∘ timeLabelMap D r) S :=
    fun q hq => (hl hq).symm
  have hid := hcomp.congr (fun q hq => heq hq) (heq hp)
  have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) =>
      A (x / bondiC D r p,y)) (hid.fderivWithin (hSU p hp))
  rw [fderivWithin_id (hSU p hp)] at he
  have hc : bondiC D r p * (x / bondiC D r p) = x :=
    mul_div_cancel₀ x (hcd p hp).2.ne'
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, hc] using he.symm

end CriticalCollapse.Mgp282
