module

public import CriticalCollapse.Proofs.Gt18U.SourceCoefficient
public import CriticalCollapse.Proofs.Gt18U.Controlled

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set MeasureTheory DoubleNull Gt18p Gt18Fix.Analysis

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1252):
explicit flux/bulk/source coefficient, fixed on the bounded family. -/
theorem flux_le_bulk_source_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) p.1 p.2 ≤
        (sourceConstant K c + 1) * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a := by
  let H := B.comparison
  let C := sourceConstant K c
  have hC : 0 ≤ C := by dsimp [C, sourceConstant]; positivity
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let e := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2)
  let q := fun p => scalarSource D r₁ r₂ φ₂ p ^ 2 / r₁ p
  let i := fun p => -partialT D r₁ p * partialU D ψ p * partialV D ψ p +
    (partialU D ψ p + partialV D ψ p) * scalarSource D r₁ r₂ φ₂ p
  have hSrc := gt18p_source_structure_explicit hK hc H.left H.right H.regular_left
    H.regular_right B.radius_left B.scalar_right B.radius_lower
  have hAll := fun u v (hp : (u, v) ∈ D) =>
    And.intro (gt18p_flux_identity hd H.left H.right
      (fun t ht => H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩) H.same_scalar hp)
      (hSrc (u, v) hp)
  obtain ⟨hSc, K, hK, hKb⟩ := gt18p_source_regular hd H
  have hqc : ContinuousOn q D := gt18p_source_density_continuous hd H
  have hψ : ContDiffOn ℝ 2 ψ D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ H.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ H.left.2.1).continuousOn
  have hEc : ContinuousOn e D := H.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hr : ContDiffOn ℝ 2 r₁ D := H.left.2.2.2.1.of_le (by norm_num)
  have htc := (contDiffOn_partialU (n := 1) hr H.left.2.1).continuousOn.add
    (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hic : ContinuousOn i D := ((htc.neg.mul huc).mul hvc).add ((huc.add hvc).mul hSc)
  let f := fun p => (C + 1) * e p + q p
  have hfc : ContinuousOn f D := (continuousOn_const.mul hEc).add hqc
  have hpos : ∀ p ∈ D, 0 ≤ f p := by
    intro p hp
    have hr0 := H.regular_left.radiusNonneg p hp
    exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg hr0 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      (div_nonneg (sq_nonneg _) hr0)
  intro a ha s hs p hp
  have hpD : p ∈ D := ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hpoint : ∀ x ∈ D, i x ≤ f x := by
    intro x hx
    exact flux_young hC (H.regular_left.radiusNonneg x hx) (hAll x.1 x.2 hx).2.2.1 (by
      intro he
      have hdiag : x.1 = x.2 := by
        by_contra hn
        exact (H.radius_left_positive x hx (lt_of_le_of_ne hx.2.1 hn)).ne' he
      have hb := hKb x hx
      rw [hdiag, sub_self, mul_zero] at hb
      exact abs_eq_zero.1 (hb.antisymm (abs_nonneg _)))
  have hsub : CentreExt.centreTriangle 0 p.2 ⊆ D :=
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hpD.2.2⟩
  have hi := past_integral_mono hp.1 hp.2.2.1 (hic.mono hsub) (hfc.mono hsub)
    (fun x hx => hpoint x (hsub (pastTriangle_subset p.1 p.2 hx)))
  have hsuba : CentreExt.centreTriangle 0 a ⊆ D :=
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans ha.2⟩
  have hle := past_integral_le hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hs.2
    (hfc.mono hsuba) (fun x hx => hpos x (hsuba hx))
  have heq : (∫ u in 0..s, ∫ v in u..a, f (u, v)) =
      (C + 1) * scalarBulk D r₁ ψ s a + sourceEnergy D r₁ r₂ φ₂ s a := by
    change (∫ u in 0..s, ∫ v in u..a, ((C + 1) * e (u, v) + q (u, v))) = _
    rw [past_integral_add hs.1 hs.2 (f := fun p => (C + 1) * e p)
      (g := q) ((continuousOn_const.mul hEc).mono hsuba) (hqc.mono hsuba)]
    simp only [intervalIntegral.integral_const_mul, scalarBulk, sourceEnergy, e, q]
  rw [(hAll p.1 p.2 hpD).1]
  exact (hi.trans hle).trans_eq heq

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1252):
explicit supremum flux/bulk/source coefficient. -/
theorem fluxMax_le_bulk_source_explicit {Λ d K c m : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a,
      fluxMax (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a ≤
        (sourceConstant K c + 1) * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a := by
  intro a ha s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.1⟩, rfl⟩⟩
  · rintro r ⟨p, hp, rfl⟩
    exact flux_le_bulk_source_explicit hd hK hc B a ha s hs p hp

end CriticalCollapse.Gt18U
