module

public import CriticalCollapse.Proofs.GtCt14d.BallJets

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.349–352): the first radius-source jet on the centre
is independent of the element of the ball and of the scalar datum. -/
theorem ball_radiusSource_pd_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    pd (deltaJ t₀ δ) d (radiusSource Λ X) (0, t) = if d then 2 * |Λ| else 0 := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hX.1.1.of_le (by norm_num)
  have g := hX.2.1 t ht
  rw [pd_radiusSource hu hr hX.1.2.1 d ht, g.1, g.2.2.2.2.1]
  cases d
  · have hz := centre_tangent_zero hδ (hr.differentiableOn two_ne_zero)
      (fun s hs => (hX.2.1 s hs).1) ht
    change partialV (deltaJ t₀ δ) X.1 (0, t) = 0 at hz
    simp only [pd, Bool.false_eq_true, ite_false, Real.exp_zero, mul_zero, zero_mul, add_zero, mul_one, hz]
  · simp only [pd, ite_true, g.2.1, Real.exp_zero, mul_one, zero_mul, add_zero]

/-- Graph node GT-CT-14 (proof L.338–342,349): first scalar partials on Γ agree with
those of the free solution for the prescribed datum. -/
theorem ball_scalar_pd_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    pd (deltaJ t₀ δ) d X.2.2 (0, t) = pd (deltaJ t₀ δ) d (centreA F) (0, t) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hA, hA0, -⟩ := centreA_props hδ hF
  cases d
  · have hz := centre_tangent_zero hδ
      ((hX.1.2.2.differentiableOn two_ne_zero).sub (hA.differentiableOn two_ne_zero))
      (f := fun q => X.2.2 q - centreA F q)
      (fun s hs => by rw [(hX.2.1 s hs).2.2.2.2.2.2.2.1, (hA0 s hs).1]; ring) ht
    have e := partialV_sub hu (hX.1.2.2.differentiableOn two_ne_zero)
      (hA.differentiableOn two_ne_zero) ht
    change partialV (deltaJ t₀ δ) (fun q => X.2.2 q - centreA F q) (0, t) =
      partialV (deltaJ t₀ δ) X.2.2 (0, t) - partialV (deltaJ t₀ δ) (centreA F) (0, t) at e
    change partialV (deltaJ t₀ δ) (fun q => X.2.2 q - centreA F q) (0, t) = 0 at hz
    rw [e] at hz
    exact sub_eq_zero.mp hz
  · exact (hX.2.1 t ht).2.2.2.2.2.2.2.2.1.trans (hA0 t ht).2.symm

/-- Graph node GT-CT-14 (proof L.349–352): the lapse source has the prescribed value
`(A[F]_t)²+2|Λ|` on Γ. -/
theorem ball_lapseSource_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    lapseSource Λ t₀ δ X (0, t) = partialV (deltaJ t₀ δ) (centreA F) (0, t) ^ 2 + 2 * |Λ| := by
  have he : partialV (deltaJ t₀ δ) X.2.2 (0, t) =
      partialV (deltaJ t₀ δ) (centreA F) (0, t) := ball_scalar_pd_gamma hδ hF hX false ht
  dsimp only [lapseSource]
  rw [he, (hX.2.1 t ht).2.2.2.2.2.2.2.2.1, (hX.2.1 t ht).2.2.2.2.1]
  simp

/-- Graph node GT-CT-14 (proof L.347,350): the scalar source vanishes on Γ. -/
theorem ball_scalarSource_gamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hMδ : M * δ ^ 2 ≤ 2)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) : scalarSource t₀ δ X (0, t) = 0 := by
  exact (gtCt14Map_gamma_scalar (Λ := Λ) hδ hF hX.1.1 hX.1.2.2
    (gtCt14Ball_Rpos hδ hMδ hX) (fun s hs => (hX.2.1 s hs).2.1) ht
    (hX.2.1 t ht).2.2.2.2.2.2.2.2.1).1

end CriticalCollapse.GtCt14
