module

public import CriticalCollapse.Proofs.BnChainC.SecondInterpolation
public import CriticalCollapse.Proofs.BnChainC.RadiusXiClosure
public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Geom

/-- Graph nodes BNCD-THM and BNC09-THM (BNCD-CLOSE §§3.5–3.7). The early first-order bounds and the near-centre
third scalar and log-lapse jets give the second and third pure ingoing
jets needed as initial data for the early transport rectangles. The
second jets follow by interpolation on vertical segments, and the
radius jets follow from the frozen null equations. -/
theorem bncdThm_early_initial_jets_from_near_centre
    {Λ a δ C A : ℝ} {J : Set ℝ} {c s X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hWidths : ∀ ε ∈ J, a < c ε ∧ c ε+δ ≤ s ε ∧ s ε ≤ X ε) :
    let D := fun ε => kM a (c ε) (X ε)
    let T := fun ε => kM a (c ε) (s ε)
    let ω := fun ε q => Real.log (Ω ε q)
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ q ∈ T ε,
      |r ε q| ≤ C ∧ |Ω ε q| ≤ C ∧
      ∀ f ∈ [r ε,φ ε,ω ε], |partialU (D ε) f q| + |partialV (D ε) f q| ≤ C) →
    (∀ ε ∈ J, ∀ q ∈ T ε, q.2-q.1 ≤ δ →
      |((partialV (D ε))^[3] (φ ε)) q| + |((partialV (D ε))^[3] (ω ε)) q| ≤ A) →
    ∃ K > 0, ∀ ε ∈ J, ∀ q ∈ T ε, q.2-q.1 ≤ δ/2 →
      ∀ k : ℕ, 2 ≤ k → k ≤ 3 →
        |((partialV (D ε))^[k] (r ε)) q| + |((partialV (D ε))^[k] (φ ε)) q| +
          |((partialV (D ε))^[k] (ω ε)) q| ≤ K := by
  intro D T ω hSol hFirst hNear
  let N := 2*C/(δ/2)+A*(δ/2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨R,hR,hRadius⟩ := bn05f_radius_xi_closure Λ C N hC hN
  refine ⟨R+2*N+A,by linarith,?_⟩
  intro ε hε q hq hGap j hj2 hj3
  obtain ⟨hac,hcs,hsX⟩ := hWidths ε hε
  have hTD : T ε ⊆ D ε := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hsX⟩
  have hsol := hSol ε hε
  have hCl := Cext206.bn17_mem_closure_interior hac
    (show c ε < X ε by linarith)
  have hseg : MapsTo (fun t : ℝ => (q.1,t)) (Icc q.2 (q.2+δ/2)) (T ε) := by
    intro t ht
    exact ⟨hq.1,hq.2.1,hq.2.2.1.trans ht.1,by linarith [ht.2,hq.2.1]⟩
  have hV {f : ℝ × ℝ → ℝ} (hf : f ∈ [r ε,φ ε,ω ε]) (p) (hp : p ∈ T ε) :
      |partialV (D ε) f p| ≤ C :=
    le_of_add_le_of_nonneg_right ((hFirst ε hε p hp).2.2 f hf) (abs_nonneg _)
  have hThird (t : ℝ) (ht : t ∈ Icc q.2 (q.2+δ/2)) :=
    hNear ε hε (q.1,t) (hseg ht) (by linarith [ht.2])
  have second {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ε))
      (hf' : f ∈ [r ε,φ ε,ω ε])
      (htop : ∀ t ∈ Icc q.2 (q.2+δ/2), |((partialV (D ε))^[3] f) (q.1,t)| ≤ A) :
      |partialV (D ε) (partialV (D ε) f) q| ≤ N := by
    have h := bn05f_vertical_intermediate_jet hsol.2.1 (by linarith : 0 < δ/2) hA hf
      (fun _ ht => hTD (hseg ht)) (fun t ht => hV hf' _ (hseg ht)) (fun t ht => by
        simpa only [show 3 = 2+1 from rfl,show 2 = 1+1 from rfl,
          Function.iterate_succ_apply',Function.iterate_zero,id_eq] using htop t ht)
    simpa only [N,Prod.mk.eta] using h
  have hφ := second hsol.2.2.2.2.1 (by simp) (fun t ht =>
    le_of_add_le_of_nonneg_left (hThird t ht) (abs_nonneg _))
  have hω : ContDiffOn ℝ 3 (ω ε) (D ε) :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hL := second hω (by simp) (fun t ht =>
    le_of_add_le_of_nonneg_right (hThird t ht) (abs_nonneg _))
  obtain ⟨hr,hΩ,hF⟩ := hFirst ε hε q hq
  have hrU := le_of_add_le_of_nonneg_left (hF (r ε) (by simp)) (abs_nonneg _)
  have hrj := hRadius (D ε) (Ω ε) (r ε) (φ ε) hsol hCl q (hTD hq)
    hr hΩ hrU (hV (by simp) q hq) (hV (f := φ ε) (by simp) q hq)
    (hV (f := ω ε) (by simp) q hq) hφ hL 0 (by omega) j (by omega)
  simp only [Function.iterate_zero,id_eq] at hrj
  interval_cases j
  · change |partialV (D ε) (partialV (D ε) (r ε)) q| ≤ R at hrj
    change |partialV (D ε) (partialV (D ε) (r ε)) q| +
      |partialV (D ε) (partialV (D ε) (φ ε)) q| +
      |partialV (D ε) (partialV (D ε) (ω ε)) q| ≤ _
    linarith
  · linarith [hNear ε hε q hq (by linarith : q.2-q.1 ≤ δ)]

end CriticalCollapse.BnChainC
