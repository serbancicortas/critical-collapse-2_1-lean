module

public import CriticalCollapse.Proofs.Cext206.GaugeJets
public import CriticalCollapse.Proofs.Cext206.AffineHolder

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull BdBondi ZClass
open scoped ENNReal

/-- Graph node CTX-GC(d), non-circular actual gauge jet producer
: finite model top₂ on a source triangle gives
the β-Hölder third jet of its actual local gauge, with β=α−1/2.
All canonical-to-ordered and null-to-rho-t derivative bridges are
proved internally; no normalized estimate is a premise. -/
theorem ctxGc_actualGauge_third_holder_of_topTwo {Λ R a K c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D)
    (hα : 1/2 < α ∧ α < 1)
    (hfin : topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    holderSemi1 (α-1/2) (Icc c (c+ℓ))
      (iteratedDerivWithin 3 (coneGauge r c ℓ) (Icc c (c+ℓ))) < ⊤ := by
  let Q := centreTriangle c (c+ℓ)
  let E := rhoTDomain Q
  have hu := uniqueDiffOn_centreTriangle (by linarith : c < c+ℓ)
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hr : ContDiffOn ℝ 3 r Q := hdev.2.2.2.2.2.1.2.2.2.1.mono hQD
  have hacc : E ⊆ closure (interior E) := by
    rw [show E = deltaJ c ℓ from C3Gauge.loc4Gauge_deltaJ c ℓ]
    exact subset_closure_interior_deltaJ c hℓ
  have ht : c3xHolderDerivativeSize 3 (α-1/2) E (pullbackRhoT r) < ⊤ :=
    (canonicalThree_holderSize_le (uniqueDiffOn_rhoTDomain hu) hacc
      (contDiffOn_pullbackRhoT hr)).trans_lt
      (le_add_self.trans_lt hfin)
  have hn := ctxGc_holderSize_rhoT_to_null (by norm_num : 2 ≤ 3)
    (show 0 ≤ α-1/2 ∧ α-1/2 ≤ 1 by constructor <;> linarith [hα.1,hα.2])
    hu (LocPos.isCompact_centreTriangle c (c+ℓ)) (convex_centreTriangle c (c+ℓ)) hr ht
  exact ctxGc_localGauge_third_holder hdev hb hℓ hsub (by linarith [hα.1]) hn

end CriticalCollapse.Cext206
