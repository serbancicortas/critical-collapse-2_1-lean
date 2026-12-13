module

public import CriticalCollapse.Proofs.Gt18U.Radius

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- Graph node GT-18p (GENERAL-THEORY L.1228): the scalar parity defect
has the explicit linear bound 2K(v-u), from its zero centre value and C² bounds. -/
theorem scalar_parity_bound {Λ d K : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrc : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K φ) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialU (CentreExt.centreTriangle 0 d) φ p -
        partialV (CentreExt.centreTriangle 0 d) φ p| ≤ 2 * K * (p.2 - p.1) := by
  let D := CentreExt.centreTriangle 0 d
  have hu := contDiffOn_partialU (n := 1) h.2.2.2.2.1 h.2.1
  have hv := contDiffOn_partialV (n := 1) h.2.2.2.2.1 h.2.1
  have hder : ∀ p ∈ D, |partialV D (fun q => partialU D φ q - partialV D φ q) p| ≤ 2 * K := by
    intro p hp
    rw [partialV_sub (h.2.1 p hp) (hu.differentiableOn (by norm_num) p hp)
      (hv.differentiableOn (by norm_num) p hp)]
    exact (abs_sub _ _).trans (by linarith only [hb.dvu p hp, hb.dvv p hp])
  intro p hp
  have hz := BPIds2.gt04_centre_scalarParity hrc
    (show (p.1, p.1) ∈ D from ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩)
  have hi := outgoing_difference_bound (hu.sub hv) h.2.1 hder hp
  simpa only [hz, sub_self, sub_zero] using hi

/-- Graph node GT-18p (GENERAL-THEORY L.1229): the radius time derivative
has the explicit linear bound 2K(v-u), from the zero centre value and C² bounds. -/
theorem radius_time_bound {Λ d K : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrc : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K r) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialT (CentreExt.centreTriangle 0 d) r p| ≤ 2 * K * (p.2 - p.1) := by
  let D := CentreExt.centreTriangle 0 d
  have hr : ContDiffOn ℝ 2 r D := h.2.2.2.1.of_le (by norm_num)
  have hu := contDiffOn_partialU (n := 1) hr h.2.1
  have hv := contDiffOn_partialV (n := 1) hr h.2.1
  have hder : ∀ p ∈ D, |partialV D (partialT D r) p| ≤ 2 * K := by
    intro p hp
    change |partialV D (fun q => partialU D r q + partialV D r q) p| ≤ 2 * K
    rw [partialV_add (h.2.1 p hp) (hu.differentiableOn (by norm_num) p hp)
      (hv.differentiableOn (by norm_num) p hp)]
    exact (abs_add_le _ _).trans (by linarith only [hb.dvu p hp, hb.dvv p hp])
  intro p hp
  have hz := (BPIds2.gt04_centre_firstOrder hrc
    (show (p.1, p.1) ∈ D from ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩)).1
  have hi := outgoing_difference_bound (hu.add hv) h.2.1 hder hp
  change |partialT D r p - (partialU D r (p.1, p.1) + partialV D r (p.1, p.1))| ≤ _ at hi
  change partialU D r (p.1, p.1) = -partialV D r (p.1, p.1) at hz
  rw [hz, neg_add_cancel, sub_zero] at hi
  exact hi

/-- GENERAL-THEORY L.1227–1230: explicit common source-structure coefficient. -/
noncomputable def sourceConstant (K c : ℝ) : ℝ := 3 * K + 2 * K / c + 1

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1227–1230):
all three source structure bounds with the explicit coefficient 3K+2K/c+1.
The internal radius comparison c is supplied by the proved uniform centre lemma. -/
theorem gt18p_source_structure_explicit {Λ d K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hrc₁ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (hrc₂ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hrb : C2Bound (CentreExt.centreTriangle 0 d) K r₁)
    (hφb : C2Bound (CentreExt.centreTriangle 0 d) K φ₂)
    (hlower : ∀ p ∈ CentreExt.centreTriangle 0 d, c * (p.2 - p.1) ≤ r₁ p) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      |scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ p| ≤
        sourceConstant K c * (|delta r₁ r₂ p| +
          |partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p| +
          r₁ p * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p|) ∧
      |partialT (CentreExt.centreTriangle 0 d) r₁ p| ≤ sourceConstant K c * r₁ p ∧
      |partialU (CentreExt.centreTriangle 0 d) φ₂ p -
        partialV (CentreExt.centreTriangle 0 d) φ₂ p| ≤ sourceConstant K c * r₁ p := by
  let D := CentreExt.centreTriangle 0 d
  have hpar := scalar_parity_bound h₂ hrc₂ hφb
  have ht := radius_time_bound h₁ hrc₁ hrb
  have hC : 0 ≤ sourceConstant K c := by unfold sourceConstant; positivity
  have hCuv : 2 * K ≤ sourceConstant K c := by unfold sourceConstant; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) hc.le]
  have hCv : K ≤ sourceConstant K c := by unfold sourceConstant; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK) hc.le]
  have hCpar : 2 * K / c ≤ sourceConstant K c := by unfold sourceConstant; linarith
  intro p hp
  have hr : 0 ≤ r₁ p := hrc₁.radiusNonneg p hp
  have hgap : 2 * K * (p.2 - p.1) ≤ (2 * K / c) * r₁ p := by
    have hi := mul_le_mul_of_nonneg_left (hlower p hp) (by positivity : 0 ≤ 2 * K / c)
    have he : (2 * K / c) * (c * (p.2 - p.1)) = 2 * K * (p.2 - p.1) := by field_simp
    rwa [he] at hi
  have hparC := (hpar p hp).trans (hgap.trans (mul_le_mul_of_nonneg_right hCpar hr))
  have htC := (ht p hp).trans (hgap.trans (mul_le_mul_of_nonneg_right hCpar hr))
  refine ⟨?_, htC, hparC⟩
  calc
    _ ≤ 2 * |delta r₁ r₂ p| * |partialU D (partialV D φ₂) p| +
        |partialT D (delta r₁ r₂) p| * |partialV D φ₂ p| +
        |partialV D (delta r₁ r₂) p| * |partialU D φ₂ p - partialV D φ₂ p| :=
      gt18p_source_abs D r₁ r₂ φ₂ p
    _ ≤ 2 * |delta r₁ r₂ p| * K + |partialT D (delta r₁ r₂) p| * K +
        |partialV D (delta r₁ r₂) p| * (sourceConstant K c * r₁ p) := by
      gcongr
      exact hφb.duv p hp
      exact hφb.dv p hp
    _ ≤ sourceConstant K c * |delta r₁ r₂ p| +
        sourceConstant K c * |partialT D (delta r₁ r₂) p| +
        sourceConstant K c * (r₁ p * |partialV D (delta r₁ r₂) p|) := by
      have h1 := mul_le_mul_of_nonneg_right hCuv (abs_nonneg (delta r₁ r₂ p))
      have h2 := mul_le_mul_of_nonneg_right hCv (abs_nonneg (partialT D (delta r₁ r₂) p))
      nlinarith only [h1, h2]
    _ = _ := by ring

end CriticalCollapse.Gt18U
