module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.DoubleNull.Reparam
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull RrChainB RrChainC Gt36

set_option autoImplicit false

/-- Pullback of the within-domain partials under the integral outgoing chart.
The identity holds for totalized partials, so it can be iterated even at points
where differentiability of an intermediate function has not been established. -/
private theorem stripChart_partials {a b : ℝ} {H : ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T ∨ T.Subsingleton) (hJ : MapsTo Prod.snd T (Icc a b)) :
    let χ := renormalizedV H b
    let inv := Function.invFunOn χ (Icc a b)
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let w := fun q : ℝ × ℝ => (q.1, inv q.2)
    let D := F '' T
    (∀ q ∈ T, w (F q) = q) ∧
    ∀ (f g : ℝ × ℝ → ℝ), (∀ q ∈ T, g (F q) = f q) → ∀ q ∈ T,
      partialU D g (F q) = partialU T f q ∧
      partialV D g (F q) = Real.exp (-H q.2) * partialV T f q := by
  intro χ inv F w D
  let K := Icc (χ a) b
  have hχ : IsIncrDiffeoOn 2 χ inv (Icc a b) K := rrF1ChDef_diffeomorphism hab 1 hH
  let C : IsNullReparam 2 id id χ inv univ univ (Icc a b) K T D := {
    hf := {
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ }
    hg := hχ
    sub := fun q hq => ⟨mem_univ _, hJ hq⟩
    image := rfl }
  have hback (q : ℝ × ℝ) (hq : q ∈ T) : w (F q) = q := (C.mem_image hq).2
  refine ⟨hback, ?_⟩
  intro f g hfg q hq
  have hqD : F q ∈ D := ⟨q, hq, rfl⟩
  rcases hT with hT | hT
  · have hD := C.uniqueDiffOn_image (by norm_num) hT
    have heq : EqOn g (f ∘ w) D := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hfg p hp).trans (congrArg f (hback p hp)).symm
    rw [partialU_congr heq hqD, partialV_congr heq hqD]
    by_cases hf : DifferentiableWithinAt ℝ f T q
    · have hp := (partials_of_reparam C (by norm_num : 1 ≤ (1 : ℕ)) hD hqD).1
        (h := f) (show DifferentiableWithinAt ℝ f T (w (F q)) by rwa [hback q hq])
      have hJinv : derivWithin inv K (F q).2 = Real.exp (-H q.2) := by
        change derivWithin inv K (χ q.2) = _
        rw [rrF1ChDef_inverseDerivative hab hH.continuousOn (hχ.mapsTo (hJ hq))]
        change Real.exp (-H (inv (χ q.2))) = _
        rw [hχ.leftInvOn (hJ hq)]
      change _ ∧ partialU D (f ∘ w) (F q) =
        derivWithin id univ (F q).1 * partialU T f (w (F q)) ∧
        partialV D (f ∘ w) (F q) =
          derivWithin inv K (F q).2 * partialV T f (w (F q)) at hp
      simpa only [hback q hq, derivWithin_univ, deriv_id, one_mul, hJinv] using hp.2
    · have hnf : ¬DifferentiableWithinAt ℝ (f ∘ w) D (F q) := by
        intro hd
        apply hf
        have hp := (partials_of_reparam C.symm (by norm_num : 1 ≤ (1 : ℕ)) hT hq).1
          (h := f ∘ w) hd
        exact hp.1.congr (fun p hp => congrArg f (hback p hp).symm) (congrArg f (hback q hq).symm)
      simp [partialU, partialV, fderivWithin_zero_of_not_differentiableWithinAt, hf, hnf]
  · have hD : D.Subsingleton := hT.image F
    have hzero {E : Set (ℝ × ℝ)} (hE : E.Subsingleton) {p : ℝ × ℝ} (hp : p ∈ E)
        (f : ℝ × ℝ → ℝ) : fderivWithin ℝ f E p = 0 := by
      have hs : E = {p} := Subset.antisymm (fun x hx => hE hx hp) (singleton_subset_iff.mpr hp)
      rw [hs, fderivWithin, ite_eq_left]
      exact hasFDerivWithinAt_singleton f p
    simp [partialU, partialV, hzero hT hq, hzero hD hqD]

/-- The outgoing Jacobian cancels in the radial operator and in the Bondi lapse.
Pointwise pullback of the operator then gives pullback of every finite iterate. -/
theorem stripChart_bondi {a b : ℝ} {H : ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T ∨ T.Subsingleton) (hJ : MapsTo Prod.snd T (Icc a b))
    (R P L : ℝ × ℝ → ℝ) :
    let χ := renormalizedV H b
    let inv := Function.invFunOn χ (Icc a b)
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let w := fun q : ℝ × ℝ => (q.1, inv q.2)
    let D := F '' T
    let r := R ∘ w
    let φ := P ∘ w
    let Ω := fun q : ℝ × ℝ => L (w q) * Real.exp (-H (inv q.2))
    (∀ q ∈ T, ∀ f : ℝ × ℝ → ℝ,
      radialOperator T R f q = radialOperator D r (f ∘ w) (F q)) ∧
    ∀ q ∈ T, ∀ j : ℕ,
      ((radialOperator T R)^[j] P) q = ((radialOperator D r)^[j] φ) (F q) ∧
      ((radialOperator T R)^[j] (bondiGamma T L R)) q =
        ((radialOperator D r)^[j] (bondiGamma D Ω r)) (F q) ∧
      ((radialOperator T R)^[j] (bondiGammabar T R)) q =
        ((radialOperator D r)^[j] (bondiGammabar D r)) (F q) ∧
      ((radialOperator T R)^[j] (partialU T P)) q =
        ((radialOperator D r)^[j] (partialU D φ)) (F q) := by
  intro χ inv F w D r φ Ω
  obtain ⟨hback, hpartials⟩ := stripChart_partials hab hH hT hJ
  change ∀ q ∈ T, w (F q) = q at hback
  have hR : ∀ q ∈ T, r (F q) = R q := fun q hq => congrArg R (hback q hq)
  have hP : ∀ q ∈ T, φ (F q) = P q := fun q hq => congrArg P (hback q hq)
  have hΩ (q : ℝ × ℝ) (hq : q ∈ T) : Ω (F q) = Real.exp (-H q.2) * L q := by
    have hinv := congrArg Prod.snd (hback q hq)
    change inv (F q).2 = q.2 at hinv
    change L (w (F q)) * Real.exp (-H (inv (F q).2)) = _
    rw [hback q hq, hinv, mul_comm]
  have hrad (f g : ℝ × ℝ → ℝ) (hf : ∀ q ∈ T, g (F q) = f q)
      (q : ℝ × ℝ) (hq : q ∈ T) :
      radialOperator D r g (F q) = radialOperator T R f q := by
    unfold radialOperator
    rw [(hpartials R r hR q hq).2, (hpartials f g hf q hq).2]
    exact rrF1Ch_radialOperator (J := fun x => Real.exp (-H x.2)) (Real.exp_ne_zero _)
  have hiter (f g : ℝ × ℝ → ℝ) (hf : ∀ q ∈ T, g (F q) = f q) (j : ℕ) :
      ∀ q ∈ T, ((radialOperator T R)^[j] f) q = ((radialOperator D r)^[j] g) (F q) := by
    induction j with
    | zero => exact fun q hq => (hf q hq).symm
    | succ j ih =>
      intro q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hrad _ _ (fun p hp => (ih p hp).symm) q hq).symm
  have hγ (q : ℝ × ℝ) (hq : q ∈ T) : bondiGamma D Ω r (F q) = bondiGamma T L R q := by
    unfold bondiGamma
    rw [hΩ q hq, (hpartials R r hR q hq).2]
    exact (rrF1Ch_bondiQuotients (ru := 0) (Real.exp_ne_zero _)).1
  have hγbar (q : ℝ × ℝ) (hq : q ∈ T) : bondiGammabar D r (F q) = bondiGammabar T R q :=
    congrArg (-2 * ·) (hpartials R r hR q hq).1
  exact ⟨fun q hq f => (hrad f (f ∘ w) (fun p hp => congrArg f (hback p hp)) q hq).symm,
    fun q hq j => ⟨hiter P φ hP j q hq, hiter _ _ hγ j q hq,
      hiter _ _ hγbar j q hq, hiter _ _ (fun p hp => (hpartials P φ hP p hp).1) j q hq⟩⟩

end CriticalCollapse.Cond
