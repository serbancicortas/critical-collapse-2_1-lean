module

public import CriticalCollapse.Proofs.BnChainC.LapseTransport
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt GGGou2

/-- Graph node BNC-08#steps-1-3: the
actual characteristic from v=u+delta stays in the backward polygon.
One near-centre bound and the displayed lower rows give a single
bound for the entire compact-parameter family. No segment geometry,
initial-value bound or differentiated equation is an extra input. -/
theorem bnc08_second_scalar_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hrows : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), δ ≤ p.2-p.1 →
      |r ε p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) (r ε) p| ≤ C ∧
      |partialV (bnc04Domain a (c ε) (X ε)) (r ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialV (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (fun q => Real.log (Ω ε q)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (r ε)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ A) :
    let S := max A (gronwallBound A (C/(2*(m*δ)))
      ((C^3+C^4+4*C^2)/(2*(m*δ))) L)
    0 ≤ S ∧ ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε))
        (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ S := by
  intro S
  refine ⟨hA.trans (le_max_left _ _),?_⟩
  intro ε hε p hp
  by_cases hpn : p.2-p.1 ≤ δ
  · exact (hnear ε hε p hp hpn).trans (le_max_left _ _)
  have hgap : δ < p.2-p.1 := lt_of_not_ge hpn
  let D := bnc04Domain a (c ε) (X ε)
  have hmap : MapsTo (fun v : ℝ => (p.1,v)) (Icc (p.1+δ) p.2) D := by
    intro v hv
    exact ⟨hp.1,hp.2.1,by linarith [hv.1],hv.2.trans hp.2.2.2⟩
  have hr (v : ℝ) (hv : v ∈ Icc (p.1+δ) p.2) : m*δ ≤ r ε (p.1,v) := by
    exact (mul_le_mul_of_nonneg_left (by linarith [hv.1]) hm.le).trans
      (hrad ε hε _ (hmap hv))
  have hi : (p.1,p.1+δ) ∈ D := hmap ⟨le_rfl,by linarith⟩
  have est := bnc08_second_scalar_transport (hs ε hε)
    (Cext206.bn17_mem_closure_interior (hleft ε hε) (hright ε hε))
    hC (mul_pos hm hδ) hA (show p.2-(p.1+δ) ≤ L by linarith [hp.1,hp.2.2.2,hspan ε hε])
    hmap (fun v hv => ⟨hr v hv,hrows ε hε _ (hmap hv) (by linarith [hv.1])⟩)
    (hnear ε hε _ hi (by dsimp; linarith)) p.2 ⟨by linarith,le_rfl⟩
  exact est.trans (le_max_right _ _)

/-- Graph node BNC-08#steps-1-3: the
source centre-normalization and first scalar derivative determine
and bound the actual ambient second lapse jet, including endpoints. -/
theorem bnc08_second_lapse_initial_bound {Λ a c X C t : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hac : a < c) (hcX : c ≤ X)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a c X) Ω r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle a c) r)
    (hΩ : ∀ s ∈ Icc a c, Ω (s,s)=1) (ht : t ∈ Icc a c)
    (hfirst : |partialU (bnc04Domain a c X) φ (t,t)| ≤ C) :
    |partialU (bnc04Domain a c X) (partialU (bnc04Domain a c X)
      (fun p => Real.log (Ω p))) (t,t)| ≤ C^2+|Λ|/2 := by
  have hTD : centreTriangle a c ⊆ bnc04Domain a c X := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans hcX⟩
  have hT := uniqueDiffOn_centreTriangle hac
  have hsT := Model2.isDoubleNullSolution_mono hs hTD hT
  have hp : (t,t) ∈ centreTriangle a c := ⟨ht.1,le_rfl,ht.2⟩
  have cw : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) (bnc04Domain a c X) :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)
  have eu := GtCore148.gt22_words_subset hTD hT hs.2.1 [true]
    (hs.2.2.2.2.1.of_le (by norm_num)) hp
  have ew := GtCore148.gt22_words_subset hTD hT hs.2.1 [true,true] cw hp
  change partialU (centreTriangle a c) φ (t,t)=partialU (bnc04Domain a c X) φ (t,t) at eu
  change partialU (centreTriangle a c) (partialU (centreTriangle a c) (fun p => Real.log (Ω p))) (t,t)=
    partialU (bnc04Domain a c X) (partialU (bnc04Domain a c X) (fun p => Real.log (Ω p))) (t,t) at ew
  rw [← ew,(bnc08_centre_lapse_values hac hsT hnorm hΩ t ht).2.2,eu]
  calc
    _ ≤ |(partialU (bnc04Domain a c X) φ (t,t))^2|+|Λ/2| := abs_sub _ _
    _ ≤ C^2+|Λ|/2 := by
      rw [abs_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hfirst 2) le_rfl

/-- Graph node BNC-08#steps-1-3:
the already bounded scalar second jet and first/mixed rows give a
uniform lapse second-jet bound everywhere in the actual polygon.
The centre initial value and every integration segment are derived. -/
theorem bnc08_second_lapse_on_polygon
    {Λ a C S L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hC : 0 ≤ C)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hnorm : ∀ ε ∈ J, Model2.IsCenterNormalized (centreTriangle a (c ε)) (r ε))
    (hΩ : ∀ ε ∈ J, ∀ t ∈ Icc a (c ε), Ω ε (t,t)=1)
    (hsecond : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ S)
    (hrows : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialV (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (Ω ε) p| ≤ C) :
    let M := max C S
    ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε))
        (fun q => Real.log (Ω ε q))) p| ≤ C^2+|Λ|/2+(2*M^2+|Λ|/2*M)*L := by
  intro M ε hε p hp
  let D := bnc04Domain a (c ε) (X ε)
  have hmap : MapsTo (fun v : ℝ => (p.1,v)) (Icc p.1 p.2) D := by
    intro v hv
    exact ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
  have hi : (p.1,p.1) ∈ D := hmap ⟨le_rfl,hp.2.2.1⟩
  have hinit := bnc08_second_lapse_initial_bound (hleft ε hε) (hright ε hε).le
    (hs ε hε) (hnorm ε hε) (hΩ ε hε) ⟨hp.1,hp.2.1⟩ (hrows ε hε _ hi).2.1
  apply bnc08_second_lapse_transport (hC.trans (le_max_left _ _))
    (show p.2-p.1 ≤ L by linarith [hp.1,hp.2.2.2,hspan ε hε])
    (hs ε hε) (Cext206.bn17_mem_closure_interior (hleft ε hε) (hright ε hε)) hmap hinit
    (fun v hv => ?_) p.2 ⟨hp.2.2.1,le_rfl⟩
  obtain ⟨hvφ,huφ,huvφ,huΩ⟩ := hrows ε hε _ (hmap hv)
  exact ⟨(hsecond ε hε _ (hmap hv)).trans (le_max_right _ _),
    hvφ.trans (le_max_left _ _),huφ.trans (le_max_left _ _),
    huvφ.trans (le_max_left _ _),huΩ.trans (le_max_left _ _)⟩

end CriticalCollapse.BnChainC
