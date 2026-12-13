module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull MeasureTheory

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the
derivative along an actual vertical source segment is the frozen v
partial, including the endpoints. -/
theorem rr63Dc2I2_verticalDerivative {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {S : Set ℝ} {u t : ℝ}
    (hF : DifferentiableWithinAt ℝ F D (u,t))
    (hmap : MapsTo (fun v : ℝ => (u,v)) S D) :
    HasDerivWithinAt (fun v : ℝ => F (u,v)) (partialV D F (u,t)) S t := by
  have hv : HasDerivWithinAt (fun v : ℝ => (u,v)) (0,1) S t :=
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact hF.hasFDerivWithinAt.comp_hasDerivWithinAt t hv hmap

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): compact C3
regularity and the vanishing centre 2-jet give both quadratic first-jet
bounds with a single finite qualitative majorant. The majorant is derived,
and is allowed to depend on the source solution and compact triangle. -/
theorem rr63Dc2I2_compactTaylor {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {uE : ℝ} {p : ℝ × ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hsub : deltaTriangle uE p ⊆ D)
    (hz : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialV D f (s,s) = 0 ∧ partialU D f (s,s) = 0 ∧
      partialV D (partialV D f) (s,s) = 0 ∧
      partialV D (partialU D f) (s,s) = 0) :
    ∃ K ≥ 0, ∀ q ∈ deltaTriangle uE p,
      |partialV D f q| ≤ K/2*(q.2-q.1)^2 ∧
      |partialU D f q| ≤ K/2*(q.2-q.1)^2 := by
  have hv2 : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hu2 : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU hf hD
  have hvv1 : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV hv2 hD
  have hvu1 : ContDiffOn ℝ 1 (partialV D (partialU D f)) D := contDiffOn_partialV hu2 hD
  have hvvv0 : ContDiffOn ℝ 0 (partialV D (partialV D (partialV D f))) D := contDiffOn_partialV hvv1 hD
  have hvvu0 : ContDiffOn ℝ 0 (partialV D (partialV D (partialU D f))) D := contDiffOn_partialV hvu1 hD
  obtain ⟨M,hM⟩ := (rr63Dc2I2_triangleCompact uE p).bddAbove_image
    (((hvvv0.continuousOn.abs).add (hvvu0.continuousOn.abs)).mono hsub)
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |partialV D (partialV D (partialV D f)) q| ≤ K ∧
      |partialV D (partialV D (partialU D f)) q| ≤ K := by
    have H := (hM (mem_image_of_mem _ hq)).trans (le_max_left M 0)
    change |partialV D (partialV D (partialV D f)) q|+
      |partialV D (partialV D (partialU D f)) q| ≤ K at H
    constructor <;> linarith only [H,abs_nonneg (partialV D (partialV D (partialV D f)) q),
      abs_nonneg (partialV D (partialV D (partialU D f)) q)]
  refine ⟨K,hK,?_⟩
  intro q hq
  have hmaps : MapsTo (fun t : ℝ => (q.1,t)) (Icc q.1 q.2) D :=
    fun t ht => hsub (rr63Dc2I2_triangleVertical hq ht)
  have hzero := hz q.1 (rr63Dc2I2_triangleVertical hq ⟨le_rfl,hq.2.2.1⟩)
  by_cases hlt : q.1 < q.2
  · have HA := rr63Dc2I2_quadraticTaylor hlt
      (fun t ht => rr63Dc2I2_verticalDerivative
        (hv2.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
      (fun t ht => rr63Dc2I2_verticalDerivative
        (hvv1.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
      hzero.1 hzero.2.2.1
      (fun t ht => (hbound _ (rr63Dc2I2_triangleVertical hq ht)).1)
      q.2 ⟨hlt.le,le_rfl⟩
    have HB := rr63Dc2I2_quadraticTaylor hlt
      (fun t ht => rr63Dc2I2_verticalDerivative
        (hu2.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
      (fun t ht => rr63Dc2I2_verticalDerivative
        (hvu1.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
      hzero.2.1 hzero.2.2.2
      (fun t ht => (hbound _ (rr63Dc2I2_triangleVertical hq ht)).2)
      q.2 ⟨hlt.le,le_rfl⟩
    exact ⟨by simpa only [div_mul_eq_mul_div] using HA,
      by simpa only [div_mul_eq_mul_div] using HB⟩
  · have heq : q.2 = q.1 := le_antisymm (not_lt.mp hlt) hq.2.2.1
    rcases q with ⟨u,v⟩
    dsimp only at heq hzero ⊢
    subst v
    simp [hzero.1,hzero.2.1]

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the C3
majorant derived on the parent triangle controls the actual two truncated
energy fluxes at every point of that triangle. -/
theorem rr63Dc2I2_compactEnergy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {uE : ℝ} {p : ℝ × ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hsub : deltaTriangle uE p ⊆ D)
    (hz : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialV D f (s,s) = 0 ∧ partialU D f (s,s) = 0 ∧
      partialV D (partialV D f) (s,s) = 0 ∧
      partialV D (partialU D f) (s,s) = 0) :
    ∃ K ≥ 0, ∀ q ∈ deltaTriangle uE p,
      deltaEnergy D f uE q ≤ K^2/10*(q.2-q.1)^5 := by
  obtain ⟨K,hK,HK⟩ := rr63Dc2I2_compactTaylor hD hf hsub hz
  have hA : ContinuousOn (partialV D f) D :=
    (contDiffOn_partialV (n := 2) hf hD).continuousOn
  have hB : ContinuousOn (partialU D f) D :=
    (contDiffOn_partialU (n := 2) hf hD).continuousOn
  refine ⟨K,hK,?_⟩
  intro q hq
  have hmapsA : MapsTo (fun t : ℝ => (q.1,t)) (Icc q.1 q.2) (deltaTriangle uE p) :=
    fun _ ht => rr63Dc2I2_triangleVertical hq ht
  have hmapsB : MapsTo (fun s : ℝ => (s,q.2)) (Icc q.1 (min q.2 uE))
      (deltaTriangle uE p) := fun s hs =>
    ⟨hq.1.trans hs.1,hs.2.trans (min_le_right _ _),
      hs.2.trans (min_le_left _ _),hq.2.2.2⟩
  exact rr63Dc2I2_fifthPowerEnergy hq.2.2.1 hq.2.1
    (hA.comp (by fun_prop) (fun _ ht => hsub (hmapsA ht)))
    (hB.comp (by fun_prop) (fun _ hs => hsub (hmapsB hs)))
    (fun _ ht => (HK _ (hmapsA ht)).1)
    (fun _ hs => (HK _ (hmapsB hs)).2)

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): normalized
energy is bounded above from compact C3 regularity, the vanishing centre
2-jet and the source radius/weight comparisons. No finite-supremum or
Taylor-majorant premise is added. -/
theorem rr63Dc2I2_compactNormalizedEnergy {D : Set (ℝ × ℝ)}
    {f R Z : ℝ × ℝ → ℝ} {uE eps Z0 : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hsub : deltaTriangle uE p ⊆ D)
    (hz : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialV D f (s,s) = 0 ∧ partialU D f (s,s) = 0 ∧
      partialV D (partialV D f) (s,s) = 0 ∧
      partialV D (partialU D f) (s,s) = 0)
    (he : 0 < eps) (hZ0 : 0 < Z0)
    (hR : ∀ q ∈ deltaTriangle uE p, q.2-q.1 ≤ 4*R q)
    (hZ : ∀ q ∈ deltaTriangle uE p, Z0 ≤ Z q) :
    BddAbove ((fun q => deltaEnergy D f uE q/(eps^2*(R q)^5*(Z q)^2)) ''
      {q ∈ deltaTriangle uE p | q.1 < q.2}) := by
  obtain ⟨K,hK,HK⟩ := rr63Dc2I2_compactEnergy hD hf hsub hz
  apply rr63Dc2I2_normalizedEnergy_bddAbove (C := 4^5*K^2/10)
    (by positivity) he hZ0
  · intro q hq
    have H := hR q hq.1
    linarith only [H,hq.2]
  · intro q hq
    exact hZ q hq.1
  · intro q hq
    have H := pow_le_pow_left₀ (sub_nonneg.mpr hq.2.le) (hR q hq.1) 5
    calc
      deltaEnergy D f uE q ≤ K^2/10*(q.2-q.1)^5 := HK q hq.1
      _ ≤ K^2/10*(4*R q)^5 := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring

end CriticalCollapse.RrChainB
