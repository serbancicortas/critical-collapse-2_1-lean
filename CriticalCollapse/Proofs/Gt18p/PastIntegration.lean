module

public import CriticalCollapse.Proofs.Gt18p.DifferenceEquations

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory DoubleNull

/-- and L.1222: the causal past inside the centre triangle. -/
def pastTriangle (u v : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ u ∧ p.1 ≤ p.2 ∧ p.2 ≤ v}

/-- Graph node GT-18p#flux-identity-and-source:
the slice of a past-region indicator removes precisely the lower null interval. -/
theorem integral_Ioi_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in 0..b, (Ioi a).indicator f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le (ha.trans hab), integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi a ∩ Ioc 0 b = Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, lt_of_le_of_lt ha h.1, h.2⟩
  rw [hs, intervalIntegral.integral_of_le hab]

/-- Graph node GT-18p#flux-identity-and-source:
Fubini on the exact past region `P(u,v)`, with its two null slice descriptions. -/
theorem past_integral_swap {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 v)) :
    (∫ x in 0..u, ∫ y in x..v, f (x, y)) =
      ∫ y in 0..v, ∫ x in 0..min u y, f (x, y) := by
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let Q := Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v
  let P := pastTriangle u v
  have hH : MeasurableSet H := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hP : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hPQ : P ⊆ Q := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩⟩
  have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hP hPQ
  have hPD : P ⊆ CentreExt.centreTriangle 0 v := by
    intro p hp
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  have hInt : IntegrableOn f P := (hf.mono hPD).integrableOn_compact hPc
  let G := H.indicator f
  have hG : IntegrableOn G Q := by
    apply (integrableOn_indicator_iff hH).2
    apply hInt.mono_set
    intro p hp
    exact ⟨hp.2.1.1, hp.2.1.2, hp.1.le, hp.2.2.2⟩
  have hG' : IntegrableOn (Function.uncurry (fun x y => G (x, y)))
      (uIoc 0 u ×ˢ uIoc 0 v) := by
    rw [uIoc_of_le hu, uIoc_of_le (hu.trans huv)]
    exact hG.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap hG'
  have hleft : (∫ x in 0..u, ∫ y in 0..v, G (x, y)) =
      ∫ x in 0..u, ∫ y in x..v, f (x, y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu] at hx
    change (∫ y in 0..v, G (x, y)) = ∫ y in x..v, f (x, y)
    have he : (fun y => G (x, y)) = (Ioi x).indicator (fun y => f (x, y)) := by
      funext y
      simp [G, H, indicator_apply]
    rw [he, intervalIntegral.integral_of_le (hu.trans huv), integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi x ∩ Ioc 0 v = Ioc x v := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, lt_of_le_of_lt hx.1 h.1, h.2⟩
    rw [hs, intervalIntegral.integral_of_le (hx.2.trans huv)]
  have hright : (∫ y in 0..v, ∫ x in 0..u, G (x, y)) =
      ∫ y in 0..v, ∫ x in 0..min u y, f (x, y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (hu.trans huv)] at hy
    change (∫ x in 0..u, G (x, y)) = ∫ x in 0..min u y, f (x, y)
    by_cases hyu : y ≤ u
    · rw [min_eq_right hyu]
      have he : (∫ x in 0..u, G (x, y)) =
          ∫ x in 0..u, ({x : ℝ | x ≤ y}).indicator (fun x => f (x, y)) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne y] with x hxy
        intro _
        simp only [G, H, indicator_apply, mem_ofPred_eq]
        simp [lt_iff_le_and_ne, hxy]
      rw [he, intervalIntegral.integral_indicator ⟨hy.1, hyu⟩]
    · rw [min_eq_left (le_of_not_ge hyu)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      simp [G, H, lt_of_le_of_lt hx.2 (lt_of_not_ge hyu)]
  rw [hleft, hright] at hswap
  exact hswap

/-- Graph node GT-18p#flux-identity-and-source:
the inner past-region integral of a continuous function is integrable in its outer variable. -/
theorem past_inner_integrable {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 v)) :
    IntervalIntegrable (fun x => ∫ y in x..v, f (x, y)) volume 0 u := by
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let P := pastTriangle u v
  let G := H.indicator f
  have hH : MeasurableSet H := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hP : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hPD : P ⊆ CentreExt.centreTriangle 0 v := by
    intro p hp
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  have hPc := (isCompact_centreTriangle v).of_isClosed_subset hP hPD
  have hInt : IntegrableOn f P := (hf.mono hPD).integrableOn_compact hPc
  have hG : IntegrableOn G (Ioc 0 u ×ˢ Ioc 0 v) := by
    apply (integrableOn_indicator_iff hH).2
    apply hInt.mono_set
    intro p hp
    exact ⟨hp.2.1.1.le, hp.2.1.2, hp.1.le, hp.2.2.2⟩
  have hGprod : Integrable G ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 v))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hG
  have houter : IntervalIntegrable (fun x => ∫ y in 0..v, G (x, y)) volume 0 u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2
    change Integrable (fun x => ∫ y in 0..v, G (x, y)) (volume.restrict (Ioc 0 u))
    simpa only [intervalIntegral.integral_of_le (hu.trans huv)] using hGprod.integral_prod_left
  apply houter.congr
  intro x hx
  rw [uIoc_of_le hu] at hx
  change (∫ y in 0..v, G (x, y)) = ∫ y in x..v, f (x, y)
  have he : (fun y => G (x, y)) = (Ioi x).indicator (fun y => f (x, y)) := by
    funext y
    simp [G, H, indicator_apply]
  rw [he, integral_Ioi_indicator hx.1.le (hx.2.trans huv)]

/-- Graph node GT-18p#flux-identity-and-source:
integration of the outgoing divergence term leaves the incoming boundary flux. -/
theorem past_integral_partialV {d u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (CentreExt.centreTriangle 0 d))
    (hf : ContDiffOn ℝ 1 f (CentreExt.centreTriangle 0 d))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d)
    (hz : ∀ t ∈ Icc 0 d, f (t, t) = 0) :
    (∫ x in 0..u, ∫ y in x..v, partialV (CentreExt.centreTriangle 0 d) f (x, y)) =
      ∫ x in 0..u, f (x, v) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.1] at hx
  change (∫ y in x..v, partialV (CentreExt.centreTriangle 0 d) f (x, y)) = f (x, v)
  have hm : MapsTo (fun y => (x, y)) (Icc x v) (CentreExt.centreTriangle 0 d) := by
    intro y hy
    exact ⟨hx.1, hy.1, hy.2.trans hp.2.2⟩
  rw [integral_partialV (hx.2.trans hp.2.1) hD hf hm,
    hz x ⟨hx.1, hx.2.trans (hp.2.1.trans hp.2.2)⟩, sub_zero]

/-- Graph node GT-18p#flux-identity-and-source:
integration of the incoming divergence term leaves the outgoing boundary flux;
the centre and initial-cone terms vanish. -/
theorem past_integral_partialU {d u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (CentreExt.centreTriangle 0 d))
    (hf : ContDiffOn ℝ 1 f (CentreExt.centreTriangle 0 d))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d)
    (hz : ∀ t ∈ Icc 0 d, f (t, t) = 0)
    (hcone : ∀ t ∈ Icc 0 d, f (0, t) = 0) :
    (∫ x in 0..u, ∫ y in x..v, partialU (CentreExt.centreTriangle 0 d) f (x, y)) =
      ∫ y in u..v, f (u, y) := by
  have hsub : CentreExt.centreTriangle 0 v ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp'
    exact ⟨hp'.1, hp'.2.1, hp'.2.2.trans hp.2.2⟩
  have hc := (contDiffOn_partialU (n := 0) hf hD).continuousOn.mono hsub
  rw [past_integral_swap hp.1 hp.2.1 hc]
  have he : (∫ y in 0..v, ∫ x in 0..min u y,
      partialU (CentreExt.centreTriangle 0 d) f (x, y)) =
      ∫ y in 0..v, (Ioi u).indicator (fun y => f (u, y)) y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (hp.1.trans hp.2.1)] at hy
    change (∫ x in 0..min u y, partialU (CentreExt.centreTriangle 0 d) f (x, y)) =
      (Ioi u).indicator (fun y => f (u, y)) y
    have hm : MapsTo (fun x => (x, y)) (Icc 0 (min u y)) (CentreExt.centreTriangle 0 d) := by
      intro x hx
      exact ⟨hx.1, hx.2.trans (min_le_right _ _), hy.2.trans hp.2.2⟩
    rw [integral_partialU (le_min hp.1 hy.1) hD hf hm,
      hcone y ⟨hy.1, hy.2.trans hp.2.2⟩, sub_zero]
    by_cases huy : u < y
    · simp [min_eq_left huy.le, huy]
    · have hyu : y ≤ u := le_of_not_gt huy
      rw [min_eq_right hyu, hz y ⟨hy.1, hy.2.trans hp.2.2⟩]
      simp [huy]
  rw [he, integral_Ioi_indicator hp.1 hp.2.1]

/-- Graph node GT-18p#flux-identity-and-source:
linearity of integration on the closed past region, with integrability proved from continuity. -/
theorem past_integral_add {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 v))
    (hg : ContinuousOn g (CentreExt.centreTriangle 0 v)) :
    (∫ x in 0..u, ∫ y in x..v, (f (x, y) + g (x, y))) =
      (∫ x in 0..u, ∫ y in x..v, f (x, y)) +
      ∫ x in 0..u, ∫ y in x..v, g (x, y) := by
  calc
    _ = ∫ x in 0..u, ((∫ y in x..v, f (x, y)) + ∫ y in x..v, g (x, y)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      change (∫ y in x..v, (f (x, y) + g (x, y))) =
        (∫ y in x..v, f (x, y)) + ∫ y in x..v, g (x, y)
      have hm : MapsTo (fun y => (x, y)) (Icc x v) (CentreExt.centreTriangle 0 v) := by
        intro y hy
        exact ⟨hx.1, hy.1, hy.2⟩
      apply intervalIntegral.integral_add
      · exact (hf.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc
          (hx.2.trans huv)
      · exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc
          (hx.2.trans huv)
    _ = _ := intervalIntegral.integral_add (past_inner_integrable hu huv hf)
      (past_inner_integrable hu huv hg)

/-- Graph node GT-18p#flux-identity-and-source:
the divergence theorem on the past triangle, with vanishing cone and centre fluxes. -/
theorem past_divergence {d u v : ℝ} {A B : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (CentreExt.centreTriangle 0 d))
    (hA : ContDiffOn ℝ 1 A (CentreExt.centreTriangle 0 d))
    (hB : ContDiffOn ℝ 1 B (CentreExt.centreTriangle 0 d))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d)
    (hAc : ∀ t ∈ Icc 0 d, A (t, t) = 0)
    (hA₀ : ∀ t ∈ Icc 0 d, A (0, t) = 0)
    (hBc : ∀ t ∈ Icc 0 d, B (t, t) = 0) :
    (∫ x in 0..u, ∫ y in x..v,
      (partialU (CentreExt.centreTriangle 0 d) A (x, y) +
        partialV (CentreExt.centreTriangle 0 d) B (x, y))) =
      (∫ y in u..v, A (u, y)) + ∫ x in 0..u, B (x, v) := by
  have hsub : CentreExt.centreTriangle 0 v ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp'
    exact ⟨hp'.1, hp'.2.1, hp'.2.2.trans hp.2.2⟩
  rw [past_integral_add hp.1 hp.2.1
      ((contDiffOn_partialU (n := 0) hA hD).continuousOn.mono hsub)
      ((contDiffOn_partialV (n := 0) hB hD).continuousOn.mono hsub),
    past_integral_partialU hD hA hp hAc hA₀, past_integral_partialV hD hB hp hBc]

/--: the sum of the outgoing and incoming `r₁`-weighted
null energy fluxes of the scalar difference, using the original-domain derivatives. -/
noncomputable def weightedFlux (D : Set (ℝ × ℝ)) (r ψ : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  (∫ y in u..v, r (u, y) * partialV D ψ (u, y) ^ 2) +
    ∫ x in 0..u, r (x, v) * partialU D ψ (x, v) ^ 2

/-- Graph node GT-18p#flux-identity-and-source:
the exact integrated `r₁`-weighted scalar-difference energy identity on `P(u,v)`.
The source is the stated `S₁`; cone and diagonal boundary terms have been proved zero. -/
theorem gt18p_flux_identity {Λ d u v : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hr₀ : ∀ t ∈ Icc 0 d, r₁ (t, t) = 0)
    (hφ₀ : ∀ t ∈ Icc 0 d, φ₁ (0, t) = φ₂ (0, t))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d) :
    weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) u v =
      ∫ x in 0..u, ∫ y in x..v,
        (-partialT (CentreExt.centreTriangle 0 d) r₁ (x, y) *
          partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) *
          partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) +
        (partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) +
          partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y)) *
          scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ (x, y)) := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let A := fun q => r₁ q * partialV D ψ q ^ 2
  let B := fun q => r₁ q * partialU D ψ q ^ 2
  have hψ : ContDiffOn ℝ 2 ψ D := h₁.2.2.2.2.1.sub h₂.2.2.2.2.1
  have hr : ContDiffOn ℝ 1 r₁ D := h₁.2.2.2.1.of_le (by norm_num)
  have hA : ContDiffOn ℝ 1 A D := hr.mul ((contDiffOn_partialV (n := 1) hψ h₁.2.1).pow 2)
  have hB : ContDiffOn ℝ 1 B D := hr.mul ((contDiffOn_partialU (n := 1) hψ h₁.2.1).pow 2)
  have hAc : ∀ t ∈ Icc 0 d, A (t, t) = 0 := by intro t ht; simp [A, hr₀ t ht]
  have hBc : ∀ t ∈ Icc 0 d, B (t, t) = 0 := by intro t ht; simp [B, hr₀ t ht]
  have hA₀ : ∀ t ∈ Icc 0 d, A (0, t) = 0 := by
    intro t ht
    have hm : MapsTo (fun x => ((0 : ℝ), x)) (Icc 0 d) D := by
      intro x hx
      exact ⟨le_rfl, hx.1, hx.2⟩
    have hz := gt18p_cone_derivative_zero hd ht
      (h₁.2.2.2.2.1.of_le (by norm_num)) (h₂.2.2.2.2.1.of_le (by norm_num)) hm hφ₀
    change r₁ (0, t) * partialV D ψ (0, t) ^ 2 = 0
    rw [show partialV D ψ (0, t) = 0 from hz]
    ring
  have hi := past_divergence h₁.2.1 hA hB hp hAc hA₀ hBc
  change (∫ x in 0..u, ∫ y in x..v, (partialU D A (x, y) + partialV D B (x, y))) =
    weightedFlux D r₁ ψ u v at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.1] at hx
  change (∫ y in x..v, (partialU D A (x, y) + partialV D B (x, y))) = _
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (hx.2.trans hp.2.1)] at hy
  have hq : (x, y) ∈ D := ⟨hx.1, hy.1, hy.2.trans hp.2.2⟩
  exact gt18p_energy_divergence h₁ h₂ hq (CentreExt.mem_closure_interior_centreTriangle hd hq)

end Gt18p
end CriticalCollapse
