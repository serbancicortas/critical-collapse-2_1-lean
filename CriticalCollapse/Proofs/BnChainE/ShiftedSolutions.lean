module

public import CriticalCollapse.Proofs.BnChainE.BulkGeometry
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.Bnc181.CentreRect
public import CriticalCollapse.Proofs.BnChainE.ExtensionGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set DoubleNull Bnc181

/-- Graph nodes BND-NC/BND-BULK, simultaneous null translation
. The frozen
solution, including all closed-domain derivatives, is translated
by GT-32 with both reparametrization derivatives equal to one. -/
theorem bndShift_solution {k : ℕ} {Λ s : ℝ}
    {D Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (himage : (fun p : ℝ × ℝ => (p.1+s,p.2+s)) '' Q = D)
    (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    IsDoubleNullSolution k Λ Q
      (fun p => Ω (p.1+s,p.2+s)) (fun p => r (p.1+s,p.2+s))
      (fun p => φ (p.1+s,p.2+s)) := by
  let R : IsNullReparam (k+1) (fun x : ℝ => s+x) (fun x => x-s)
      (fun x => s+x) (fun x => x-s) univ univ univ univ Q D :=
    ⟨GtMisc.gt19_translation_diffeo _ s,GtMisc.gt19_translation_diffeo _ s,
      fun _ _ => ⟨mem_univ _,mem_univ _⟩,by simpa only [add_comm s] using himage.symm⟩
  have hder (x : ℝ) : derivWithin (fun x => s+x) univ x=1 := by simp
  simpa only [add_comm s] using
    (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl)
      (fun p _ => by rw [hder,hder]; simp [add_comm s])).mp hs

/-- Graph nodes BND-NC/BND-BULK, the actual translated polygon
. Both endpoints move by the same
source shift, and the diagonal is preserved. -/
theorem bndShift_polygon (a c H s : ℝ) :
    (fun p : ℝ × ℝ => (p.1+s,p.2+s)) ''
      bnc04Domain (a-s) (c-s) (H-s) = bnc04Domain a c H := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨by linarith [hq.1],by linarith [hq.2.1],
      by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
  · intro hp
    refine ⟨(p.1-s,p.2-s),⟨by linarith [hp.1],by linarith [hp.2.1],
      by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩,?_⟩
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- Graph nodes BND-NC/BND-BULK, within-domain translated
directional derivatives. MapsTo
suffices, so the identity also applies after restriction to P_k. -/
theorem bndShift_partial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {s : ℝ}
    (hQ : UniqueDiffOn ℝ Q) (hf : DifferentiableOn ℝ f D)
    (hm : MapsTo (fun p : ℝ × ℝ => (p.1+s,p.2+s)) Q D)
    {p : ℝ × ℝ} (hp : p ∈ Q) (v : ℝ × ℝ) :
    bndPartial Q v (fun p => f (p.1+s,p.2+s)) p =
      bndPartial D v f (p.1+s,p.2+s) := by
  have hpath : HasFDerivAt (fun p : ℝ × ℝ => (p.1+s,p.2+s))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := (hasFDerivAt_id p).add_const (s,s)
  have hd := ((hf _ (hm hp)).hasFDerivWithinAt.comp p hpath.hasFDerivWithinAt hm).fderivWithin (hQ p hp)
  simp only [ContinuousLinearMap.comp_id] at hd
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] E => A v) hd

/-- Graph nodes BND-NC/BND-BULK, the complete translated
source W.
Every coordinate agrees with the original solution jet, even
on the moving closed edges. -/
theorem bndShift_jet {D Q : Set (ℝ × ℝ)} {s : ℝ}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hX : ContDiffOn ℝ 2 X D)
    (hm : MapsTo (fun p : ℝ × ℝ => (p.1+s,p.2+s)) Q D)
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    bndJet Q (fun p => X (p.1+s,p.2+s)) p = bndJet D X (p.1+s,p.2+s) := by
  have he (v : ℝ × ℝ) : EqOn
      (bndPartial Q v (fun p => X (p.1+s,p.2+s)))
      (fun p => bndPartial D v X (p.1+s,p.2+s)) Q :=
    fun p hp => bndShift_partial hQ (hX.differentiableOn two_ne_zero) hm hp v
  have hsecond (v : ℝ × ℝ) :
      bndPartial Q v (bndPartial Q v (fun p => X (p.1+s,p.2+s))) p =
        bndPartial D v (bndPartial D v X) (p.1+s,p.2+s) := by
    change fderivWithin ℝ _ Q p v = _
    rw [fderivWithin_congr (he v) (he v hp)]
    exact bndShift_partial hQ
      ((bndBulk_partial_regular v hD hX).differentiableOn one_ne_zero) hm hp v
  simp only [bndJet,he (1,0) hp,he (0,1) hp,hsecond (1,0),hsecond (0,1)]

/-- Graph node BND-BULK, actual translated solution on P_k
. The source polygon solution
and its positive radius imply the bulk solution. No translated
PDE or candidate radius bound is an additional premise. -/
theorem bndBulk_shifted_solution {a c H s uTop X₁ δ Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (ha : a-s < uTop) (hc : c=uTop+s)
    (hδ : 0 < δ) (hX : uTop+δ/2 < X₁) (hH : X₁+s ≤ H)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω r φ)
    (hr : ∀ p ∈ bnc04Domain a c H, p ∉ centerLine → 0 < r p) :
    IsDoubleNullSolution 3 Λ (bndBulkDomain (a-s) uTop X₁ δ)
      (fun p => Ω (p.1+s,p.2+s)) (fun p => r (p.1+s,p.2+s))
      (fun p => φ (p.1+s,p.2+s)) ∧
      ∀ p ∈ bndBulkDomain (a-s) uTop X₁ δ, 0 < r (p.1+s,p.2+s) := by
  have hsub : bndBulkDomain (a-s) uTop X₁ δ ⊆ bnc04Domain (a-s) (c-s) (H-s) := by
    intro p hp
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1+s,p.2+s))
      (bndBulkDomain (a-s) uTop X₁ δ) (bnc04Domain a c H) := by
    intro p hp
    rw [← bndShift_polygon a c H s]
    exact mem_image_of_mem _ (hsub hp)
  refine ⟨Model2.isDoubleNullSolution_mono
    (bndShift_solution (bndShift_polygon a c H s) hs) hsub
      (bndBulk_domain_calculus ha hX).2.2.2.1,?_⟩
  intro p hp
  apply hr _ (hmap hp)
  change ¬ p.1+s=p.2+s
  linarith [hp.2.2.1]

end CriticalCollapse.BnChainE
