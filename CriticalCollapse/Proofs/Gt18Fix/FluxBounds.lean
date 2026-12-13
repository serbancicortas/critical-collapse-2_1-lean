module

public import CriticalCollapse.Proofs.Gt18Fix.SourceBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- The squared source norm in L²(1/r) on Δ_s. -/
noncomputable def sourceEnergy (D : Set (ℝ × ℝ)) (r₁ r₂ φ₂ : ℝ × ℝ → ℝ)
    (s d : ℝ) : ℝ :=
  ∫ u in 0..s, ∫ v in u..d, scalarSource D r₁ r₂ φ₂ (u, v) ^ 2 / r₁ (u, v)

/-- The scalar flux supremum E(s) on Δ_s. -/
noncomputable def fluxMax (D : Set (ℝ × ℝ)) (r ψ : ℝ × ℝ → ℝ) (s d : ℝ) : ℝ :=
  sSup ((fun p => weightedFlux D r ψ p.1 p.2) '' pastTriangle s d)

/-- Graph node GT-18p#source-L2-gronwall-closure:
the scalar Young inequality used in the flux identity, including zero radius. -/
lemma flux_young {C r t u v S : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (ht : |t| ≤ C * r) (hS : r = 0 → S = 0) :
    -t * u * v + (u + v) * S ≤ (C + 1) * (r * (u ^ 2 + v ^ 2)) + S ^ 2 / r := by
  rcases hr.eq_or_lt with he | hr
  · have ht0 : t = 0 := by
      apply abs_eq_zero.1
      have hh : |t| ≤ 0 := by simpa only [← he, mul_zero] using ht
      exact hh.antisymm (abs_nonneg _)
    rw [← he, ht0, hS he.symm]
    simp
  have huv : |u * v| ≤ u ^ 2 + v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (u + v), sq_nonneg (u - v)]
  have hterm : -t * u * v ≤ C * r * (u ^ 2 + v ^ 2) := by
    calc
      _ ≤ |-t * u * v| := le_abs_self _
      _ = |t| * |u * v| := by simp only [abs_mul, abs_neg]; ring
      _ ≤ _ := mul_le_mul ht huv (abs_nonneg _) (mul_nonneg hC hr.le)
  have he : r * (S ^ 2 / r) = S ^ 2 := by field_simp
  have hs : (u + v) * S ≤ r * (u ^ 2 + v ^ 2) + S ^ 2 / r := by
    apply (mul_le_mul_iff_right₀ hr).1
    have hsum : 0 ≤ r ^ 2 * (u ^ 2 + v ^ 2) := mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith only [sq_nonneg (r * u - S), sq_nonneg (r * v - S), he, hsum]
  nlinarith only [hterm, hs]

/-- Graph node GT-18p#source-L2-gronwall-closure:
nonnegative past integrals increase when either null endpoint increases. -/
lemma past_integral_le {u v s d : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    (huv : u ≤ v) (hvd : v ≤ d) (hsd : s ≤ d)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 d))
    (hpos : ∀ p ∈ CentreExt.centreTriangle 0 d, 0 ≤ f p) :
    (∫ x in 0..u, ∫ y in x..v, f (x, y)) ≤ ∫ x in 0..s, ∫ y in x..d, f (x, y) := by
  have hsub : CentreExt.centreTriangle 0 v ⊆ CentreExt.centreTriangle 0 d :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans hvd⟩
  have h1 : (∫ x in 0..u, ∫ y in x..v, f (x, y)) ≤ ∫ x in 0..u, ∫ y in x..d, f (x, y) := by
    apply intervalIntegral.integral_mono_on hu (past_inner_integrable hu huv (hf.mono hsub))
      (past_inner_integrable hu (huv.trans hvd) hf)
    intro x hx
    have hxd := hx.2.trans (huv.trans hvd)
    have hm : MapsTo (fun y => (x, y)) (Icc x d) (CentreExt.centreTriangle 0 d) :=
      fun y hy => ⟨hx.1, hy.1, hy.2⟩
    apply intervalIntegral.integral_mono_interval le_rfl (hx.2.trans huv) hvd
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hpos (x, y) ⟨hx.1, hy.1.le, hy.2⟩
    · exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hxd
  apply h1.trans
  apply intervalIntegral.integral_mono_interval le_rfl hu hus
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact intervalIntegral.integral_nonneg (hx.2.trans hsd)
      (fun y hy => hpos (x, y) ⟨hx.1.le, hy.1, hy.2⟩)
  · exact past_inner_integrable (hu.trans hus) hsd hf

/-- Graph node GT-18p#source-L2-gronwall-closure:
the actual flux is controlled by scalar bulk energy and the squared source norm.
The coefficient is fixed on the ambient solution before all smaller triangles. -/
theorem gt18p_flux_le_bulk_source {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) p.1 p.2 ≤
        C * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a +
          sourceEnergy (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ s a := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let e := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2)
  let q := fun p => scalarSource D r₁ r₂ φ₂ p ^ 2 / r₁ p
  let i := fun p => -partialT D r₁ p * partialU D ψ p * partialV D ψ p +
    (partialU D ψ p + partialV D ψ p) * scalarSource D r₁ r₂ φ₂ p
  obtain ⟨C, hC, hAll⟩ := gt18p_fluxIdentityAndSource hd H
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
  refine ⟨C + 1, by positivity, ?_⟩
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

end CriticalCollapse.Gt18Fix.Analysis
