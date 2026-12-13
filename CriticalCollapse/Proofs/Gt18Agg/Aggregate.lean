module

public import CriticalCollapse.Proofs.Gt18U.LocalClosure

@[expose] public section

namespace CriticalCollapse.Gt18Agg

open Set DoubleNull Gt18p

/-- GENERAL-THEORY L.1214: the pointwise
maximum of the value and all ordered within-domain coordinate derivatives
through order two. Every derivative is taken within the same supplied domain. -/
noncomputable def c2JetSize (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  max |f p| (max |partialU D f p| (max |partialV D f p|
    (max |partialU D (partialU D f) p| (max |partialU D (partialV D f) p|
      (max |partialV D (partialU D f) p| |partialV D (partialV D f) p|)))))

/-- GENERAL-THEORY L.1214: the C² norm is the
supremum of the absolute values of the value and coordinate derivatives of
orders one and two on D. The outer maximum gives zero on an empty domain;
for C² fields on a compact triangle the supremum is finite and bounds all
seven components, as proved below. No ambient differentiability is used. -/
noncomputable def c2Norm (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  max 0 (sSup (c2JetSize D f '' D))

/-- GENERAL-THEORY L.1214 L.45–75: exactly the maximum,
over the two solutions, of the sum of their lapse, radius and scalar C² norms
on the original closed triangle Δ(0,d). -/
noncomputable def N2 (d : ℝ) (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : ℝ :=
  max (c2Norm (CentreExt.centreTriangle 0 d) Ω₁ +
      c2Norm (CentreExt.centreTriangle 0 d) r₁ + c2Norm (CentreExt.centreTriangle 0 d) φ₁)
    (c2Norm (CentreExt.centreTriangle 0 d) Ω₂ +
      c2Norm (CentreExt.centreTriangle 0 d) r₂ + c2Norm (CentreExt.centreTriangle 0 d) φ₂)

/-- Graph node GT-18p (GENERAL-THEORY L.1214): a C² norm is nonnegative. -/
theorem c2Norm_nonneg (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ c2Norm D f := le_max_left _ _

/-- Graph node GT-18p (GENERAL-THEORY L.1214): C² regularity
within D makes all seven jet components continuous within D. -/
theorem continuousOn_c2JetSize {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) :
    ContinuousOn (c2JetSize D f) D := by
  have hu : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_partialU hf hD
  have hv : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hD
  have huu := (contDiffOn_partialU (n := 0) hu hD).continuousOn
  have huv := (contDiffOn_partialU (n := 0) hv hD).continuousOn
  have hvu := (contDiffOn_partialV (n := 0) hu hD).continuousOn
  have hvv := (contDiffOn_partialV (n := 0) hv hD).continuousOn
  exact hf.continuousOn.abs.sup (hu.continuousOn.abs.sup
    (hv.continuousOn.abs.sup (huu.abs.sup (huv.abs.sup (hvu.abs.sup hvv.abs)))))

/-- Graph node GT-18p (GENERAL-THEORY L.1214): on a compact domain,
a bound on the within-domain C² norm bounds every clause of Gt18U.C2Bound. -/
theorem c2Bound_of_c2Norm_le {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {K : ℝ}
    (hcomp : IsCompact D) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 2 f D) (hK : c2Norm D f ≤ K) : Gt18U.C2Bound D K f := by
  have hb : BddAbove (c2JetSize D f '' D) :=
    (hcomp.image_of_continuousOn (continuousOn_c2JetSize hf hD)).bddAbove
  have hp : ∀ p ∈ D, c2JetSize D f p ≤ K := by
    intro p hp
    exact (le_csSup hb (mem_image_of_mem _ hp)).trans
      ((le_max_right _ _).trans hK)
  have hparts : ∀ p ∈ D,
      |f p| ≤ K ∧ |partialU D f p| ≤ K ∧ |partialV D f p| ≤ K ∧
      |partialU D (partialU D f) p| ≤ K ∧ |partialU D (partialV D f) p| ≤ K ∧
      |partialV D (partialU D f) p| ≤ K ∧ |partialV D (partialV D f) p| ≤ K := by
    intro p hpD
    simpa only [c2JetSize, max_le_iff] using hp p hpD
  exact ⟨fun p hp => (hparts p hp).1,
    fun p hp => (hparts p hp).2.1,
    fun p hp => (hparts p hp).2.2.1,
    fun p hp => (hparts p hp).2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.1,
    fun p hp => (hparts p hp).2.2.2.2.2.2⟩

/-- Graph node GT-18p (GENERAL-THEORY L.1214): on a nonempty domain,
pointwise bounds on all seven components give the corresponding C² norm bound.
Together with c2Bound_of_c2Norm_le this identifies the norm as the usual maximum
of the coordinate sup norms on a compact C² domain. -/
theorem c2Norm_le_of_c2Bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {K : ℝ}
    (hne : D.Nonempty) (H : Gt18U.C2Bound D K f) : c2Norm D f ≤ K := by
  obtain ⟨p, hp⟩ := hne
  have hK : 0 ≤ K := (abs_nonneg _).trans (H.value p hp)
  apply max_le hK
  apply csSup_le ⟨c2JetSize D f p, mem_image_of_mem _ hp⟩
  rintro _ ⟨q, hq, rfl⟩
  simpa only [c2JetSize, max_le_iff] using
    And.intro (H.value q hq) ⟨H.du q hq, H.dv q hq, H.duu q hq,
      H.duv q hq, H.dvu q hq, H.dvv q hq⟩

/-- Graph node GT-18p (GENERAL-THEORY L.1214): nonnegativity
of the three norms in each sum makes N₂≤K bound each of the six field norms. -/
theorem N2_component_bounds {d K : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (hN : N2 d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ ≤ K) :
    c2Norm (CentreExt.centreTriangle 0 d) Ω₁ ≤ K ∧
    c2Norm (CentreExt.centreTriangle 0 d) Ω₂ ≤ K ∧
    c2Norm (CentreExt.centreTriangle 0 d) r₁ ≤ K ∧
    c2Norm (CentreExt.centreTriangle 0 d) r₂ ≤ K ∧
    c2Norm (CentreExt.centreTriangle 0 d) φ₁ ≤ K ∧
    c2Norm (CentreExt.centreTriangle 0 d) φ₂ ≤ K := by
  obtain ⟨h1, h2⟩ := max_le_iff.mp hN
  have hΩ₁ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) Ω₁
  have hΩ₂ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) Ω₂
  have hr₁ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) r₁
  have hr₂ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) r₂
  have hφ₁ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) φ₁
  have hφ₂ := c2Norm_nonneg (CentreExt.centreTriangle 0 d) φ₂
  exact ⟨by linarith only [h1, hr₁, hφ₁], by linarith only [h2, hr₂, hφ₂],
    by linarith only [h1, hΩ₁, hφ₁], by linarith only [h2, hΩ₂, hφ₂],
    by linarith only [h1, hΩ₁, hr₁], by linarith only [h2, hΩ₂, hr₂]⟩

/-- GENERAL-THEORY L.1214 L.45–75: the fixed common radial
lower bound on an open neighbourhood of the entire diagonal Γ in Δ(0,d).
This asks for no strict radius positivity away from Γ. -/
def RadialLower (d c₀ : ℝ) (r₁ r₂ : ℝ × ℝ → ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    (∀ t, (t, t) ∈ CentreExt.centreTriangle 0 d → (t, t) ∈ U) ∧
    ∀ p ∈ CentreExt.centreTriangle 0 d ∩ U,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₁ p ∧
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₂ p

/-- Graph node GT-18p (GENERAL-THEORY L.1210–1214): the exact
aggregate source premise implies every per-field clause of the more general
Gt18U.BoundedComparison. Compactness and derivative continuity are proved
from the source domain and its ContDiffOn hypotheses. -/
theorem boundedComparison_of_aggregate {Λ d K c₀ : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : Gt18Fix.SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    (hρ : RadialLower d c₀ r₁ r₂) (hN : N2 d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ ≤ K) :
    Gt18U.BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  obtain ⟨hΩ₁, hΩ₂, hr₁, hr₂, hφ₁, hφ₂⟩ := N2_component_bounds hN
  have hcomp := isCompact_centreTriangle d
  have hD := CentreExt.uniqueDiffOn_centreTriangle hd
  exact ⟨H,
    c2Bound_of_c2Norm_le hcomp hD H.left.2.2.1 hΩ₁,
    c2Bound_of_c2Norm_le hcomp hD H.right.2.2.1 hΩ₂,
    c2Bound_of_c2Norm_le hcomp hD (H.left.2.2.2.1.of_le (by norm_num)) hr₁,
    c2Bound_of_c2Norm_le hcomp hD (H.right.2.2.2.1.of_le (by norm_num)) hr₂,
    c2Bound_of_c2Norm_le hcomp hD H.left.2.2.2.2.1 hφ₁,
    c2Bound_of_c2Norm_le hcomp hD H.right.2.2.2.2.1 hφ₂, hρ⟩

/-- Graph node GT-18p#source-L2-gronwall-closure (GENERAL-THEORY L.1247–1253,
 L.45–75): K,c₀ and their positivity precede δ₁,C;
then every d, six fields, source comparison, fixed near-centre radial condition
and exact aggregate N₂≤K give the full source-L², energy and field closure on
every 0<a≤min(d,δ₁). The analysis is supplied by the unchanged Gt18U theorem. -/
theorem gt18p_sourceL2GronwallClosure_aggregate
    (K : ℝ) (hK : 0 < K) (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ δ₁ > 0, ∃ C > 0, δ₁ ≤ 1 ∧ C * δ₁ ≤ 1 / 2 ∧
      ∀ (Λ d : ℝ), 0 < d → ∀ (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ),
      Gt18Fix.SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ →
      RadialLower d c₀ r₁ r₂ → N2 d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ ≤ K →
      ∀ a, 0 < a → a ≤ min d δ₁ →
      Gt18U.ClosureOn d a C Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  obtain ⟨δ₁, hδ, C, hC, hδ1, hsmall, hclose⟩ :=
    Gt18U.gt18p_sourceL2GronwallClosure K hK c₀ hc
  refine ⟨δ₁, hδ, C, hC, hδ1, hsmall, ?_⟩
  intro Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H hρ hN a ha hamin
  exact hclose Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂
    (boundedComparison_of_aggregate hd H hρ hN) a ha hamin

/-- Graph node GT-18p (GENERAL-THEORY L.1210–1219, L.45–75): the same uniform constants chosen from K,c₀ before the domain
and fields yield equality of radius, lapse and scalar on every allowed triangle,
under precisely the source aggregate C² bound and near-centre radial condition. -/
theorem gt18p_localUniqueness_aggregate
    (K : ℝ) (hK : 0 < K) (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ δ₁ > 0, ∃ C > 0, δ₁ ≤ 1 ∧ C * δ₁ ≤ 1 / 2 ∧
      ∀ (Λ d : ℝ), 0 < d → ∀ (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ),
      Gt18Fix.SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ →
      RadialLower d c₀ r₁ r₂ → N2 d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ ≤ K →
      ∀ a, 0 < a → a ≤ min d δ₁ →
      EqOn r₁ r₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn Ω₁ Ω₂ (CentreExt.centreTriangle 0 a) ∧
      EqOn φ₁ φ₂ (CentreExt.centreTriangle 0 a) := by
  obtain ⟨δ₁, hδ, C, hC, hδ1, hsmall, hclose⟩ :=
    gt18p_sourceL2GronwallClosure_aggregate K hK c₀ hc
  refine ⟨δ₁, hδ, C, hC, hδ1, hsmall, ?_⟩
  intro Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H hρ hN a ha hamin
  have hpzero := (hclose Λ d hd Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ H hρ hN a ha hamin).2
  refine ⟨fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.2.1, ?_,
    fun p hp => sub_eq_zero.1 (hpzero p hp).2.2.1⟩
  intro p hp
  have hpD : p ∈ CentreExt.centreTriangle 0 d :=
    ⟨hp.1, hp.2.1, hp.2.2.trans (hamin.trans (min_le_left _ _))⟩
  exact Real.log_injOn_pos (H.left.2.2.2.2.2.1 p hpD)
    (H.right.2.2.2.2.2.1 p hpD) (sub_eq_zero.1 (hpzero p hp).2.2.2.2)

end CriticalCollapse.Gt18Agg
