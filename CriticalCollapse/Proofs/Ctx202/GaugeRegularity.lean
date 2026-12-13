module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b

/-- Graph node CTX-GC(d): the third gauge
jet is twice the second within-interval derivative of the original
model centre slope a(t)=partial-v r(t,t). No normalized quantity enters
this formula, so its use for the model-to-normalized implication is
non-circular. The C3 regularity is a conclusion of the source hypotheses. -/
theorem ctxGc_third_model_formula {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    ContDiffOn ℝ 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) ∧
    ∀ v ∈ Icc u₁ (u₁+ℓ),
      iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v =
        2*iteratedDerivWithin 2 (fun t => partialV D r (t,t)) (Icc u₁ (u₁+ℓ)) v := by
  obtain ⟨hreg,_,hfirst,_⟩ := ctxPersStep0_localGauge_jets hdev hb (by linarith) hsub
  refine ⟨hreg,?_⟩
  intro v hv
  have he : EqOn (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
      (fun t => 2*partialV D r (t,t)) (Icc u₁ (u₁+ℓ)) := fun t ht => (hfirst t ht).1
  calc iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v =
      iteratedDerivWithin 2 (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ)) v :=
        congrFun iteratedDerivWithin_succ' v
    _ = iteratedDerivWithin 2 (fun t => 2*partialV D r (t,t)) (Icc u₁ (u₁+ℓ)) v :=
      iteratedDerivWithin_congr he hv
    _ = _ := iteratedDerivWithin_const_mul_field 2 _

end CriticalCollapse.Ctx202
