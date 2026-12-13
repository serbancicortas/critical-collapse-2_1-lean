module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeSecond

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b

/-- Graph node CTX-PERS#step0: every
ordered second radius partial in the local normalized gauge is
bounded uniformly by `|K₁| K⁴`, where the P1 geometry bound is one
permissible `K₁`. The assertion includes the entire closed triangle. -/
theorem ctxPersStep0_normalizedRadius_second
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
    let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
    ∀ b₁ b₂ : Bool, ∀ p ∈ Db,
      |pd Db b₁ (pd Db b₂ rb) p| ≤ |geometryBound K a (|Λ|)| * K ^ 4 := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let J := f '' I
  let fi := Function.invFunOn f I
  let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
  let rb := fun p : ℝ × ℝ => r (fi p.1,fi p.2)
  let G := |geometryBound K a (|Λ|)|
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif,_hfa,hfb,_hder,_hpos,htri,_hnew,_hRC,_hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  have hDb : UniqueDiffOn ℝ Db := by
    change Db = centreTriangle c (f b) at htri
    exact htri ▸ uniqueDiffOn_centreTriangle hfb
  have hbox : Q ⊆ I ×ˢ I := fun q hq =>
    ⟨⟨hq.1,hq.2.1.trans hq.2.2⟩,⟨hq.1.trans hq.2.1,hq.2.2⟩⟩
  have hcoord : ∀ p ∈ Db, p.1 ∈ J ∧ p.2 ∈ J := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨hdif.mapsTo (hbox hq).1,hdif.mapsTo (hbox hq).2⟩
  have hmap : MapsTo (fun p : ℝ × ℝ => (fi p.1,fi p.2)) Db Q := by
    rintro p ⟨q,hq,rfl⟩
    change (fi (f q.1),fi (f q.2)) ∈ Q
    have huinv : fi (f q.1) = q.1 := hdif.leftInvOn (hbox hq).1
    have hvinv : fi (f q.2) = q.2 := hdif.leftInvOn (hbox hq).2
    simpa only [huinv,hvinv] using hq
  have hfi : ContDiffOn ℝ 2 fi J := hdif.contDiffOn_inv.of_le (by norm_num)
  have hr : ContDiffOn ℝ 2 r Q := hsQ.2.2.2.1.of_le (by norm_num)
  have hInv := ctxPersStep0_inverseGauge_jets ha hdev hb hcb hsub
  have hInv1 : ∀ y ∈ J, |derivWithin fi J y| ≤ K/2 :=
    fun y hy => (hInv y hy).1
  have hInv2 : ∀ y ∈ J, |iteratedDerivWithin 2 fi J y| ≤ G*K^3/4 :=
    fun y hy => (hInv y hy).2
  have hfirst : ∀ c₁ : Bool, ∀ q ∈ Q, |pd Q c₁ r q| ≤ K := by
    intro c₁ q hq
    have hh := ctxPersP1_radiusFirst_bounds hdev hb (hsub hq)
    cases c₁
    · change |partialV Q r q| ≤ K
      rw [Model2.partialV_subset hQD hQ hq
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hQD hq))]
      exact hh.2
    · change |partialU Q r q| ≤ K
      rw [Model2.partialU_subset hQD hQ hq
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hQD hq))]
      exact hh.1
  have hsecond : ∀ b₁ b₂ : Bool, ∀ q ∈ Q,
      |pd Q b₁ (pd Q b₂ r) q| ≤ G := by
    intro b₁ b₂ q hq
    have hw := word_subset hQD hQ hs.2.1 2
      (hs.2.2.2.1.of_le (by norm_num)) (![b₁,b₂]) hq
    have he : pd Q b₁ (pd Q b₂ r) q = pd D b₁ (pd D b₂ r) q := by
      simpa [List.ofFn_succ,pd] using hw
    rw [he]
    have hh := ctxPersP1_geometry hdev hb (hsub hq)
    have hG : geometryBound K a (|Λ|) ≤ G := le_abs_self _
    have hU := abs_nonneg (partialU D (fun p => Real.log (Ω p)) q)
    have hV := abs_nonneg (partialV D (fun p => Real.log (Ω p)) q)
    have hUU := abs_nonneg (partialU D (partialU D r) q)
    have hUV := abs_nonneg (partialU D (partialV D r) q)
    have hVU := abs_nonneg (partialV D (partialU D r) q)
    have hVV := abs_nonneg (partialV D (partialV D r) q)
    cases b₁ <;> cases b₂ <;> simp [pd] <;> linarith
  intro b₁ b₂ p hp
  exact ctxPersStep0_pullback_second_bound hQ hDb hdif.uniqueDiffOn'
    hK1 (abs_nonneg _) hcoord hmap hfi hr hInv1 hInv2 hfirst hsecond b₁ b₂ hp

end CriticalCollapse.CtxSmall2
