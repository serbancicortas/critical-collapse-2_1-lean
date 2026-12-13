module

public import CriticalCollapse.Proofs.CtxSmall3.Kappa
public import CriticalCollapse.Proofs.C3xK.CompactBounds

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt BdBondi DoubleNull CextO2 Loc4b Loc4 CtxSmall2 C3xK

/-- Graph node CTX-PERS#step0, P-closed:
compactness supplies one (K) constant, and the same resulting lower-order
constant controls every local centre-normalized gauge, uniformly in the
restart centre. The pointwise κ carrier is `LowerOrderSizeBound`. -/
theorem ctxPersStep0_closedKappaBound
    {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hsub : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ c b : ℝ, 0 ≤ c → c < b → b ≤ a →
        let Q := centreTriangle c b
        let I := Icc c b
        let f := C3Gauge.loc4GaugeMap Q r c
        let fi := Function.invFunOn f I
        let Db := (fun p : ℝ × ℝ => (f p.1,f p.2)) '' Q
        let E := rhoTDomain Db
        let rb := pullbackRhoT (fun p : ℝ × ℝ => r (fi p.1,fi p.2))
        let φb := pullbackRhoT (fun p : ℝ × ℝ => φ (fi p.1,fi p.2))
        let Ωb := pullbackRhoT (fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
          (derivWithin f I (fi p.1) * derivWithin f I (fi p.2)))
        let Rb := avgI 0 (partialU E rb)
        LowerOrderSizeBound Λ
          (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) E Ωb rb φb Rb := by
  obtain ⟨K,hK⟩ := c3xK_compactBounds hdev hΛ hsub hv
  have hb : LowerBounds K (lowerRegion a D) D Ω r φ := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intro p hp
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.2
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.2
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.1
    · exact (hK.2 p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.2
  refine ⟨K,hK.1,?_⟩
  intro c b hc hcb hba
  have ha : 0 ≤ a := le_trans hc (le_trans hcb.le hba)
  have hlocal : centreTriangle c b ⊆ lowerRegion a D := by
    intro p hp
    have hp0 : p ∈ centreTriangle 0 a :=
      ⟨hc.trans hp.1,hp.2.1,hp.2.2.trans hba⟩
    exact ⟨hp0.1,hp0.2.1,hp0.2.2,hsub hp0⟩
  exact ctxPersStep0_normalizedKappaBound ha hdev hb hcb hlocal

end CriticalCollapse.CtxSmall3
