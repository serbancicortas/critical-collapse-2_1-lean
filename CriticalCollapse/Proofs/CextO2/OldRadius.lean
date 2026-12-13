module

public import CriticalCollapse.Proofs.CextO2.NullThird
public import CriticalCollapse.Proofs.CextO2.OldEdges

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO ZClass DoubleNull
open scoped ENNReal

/-- Graph node CTX-STRIP, radius bottom-edge calculus
: the third within-edge radius derivative is the
actual pure u third partial, including both boundary endpoints. -/
theorem thirdWithin_horizontalTrace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {r : ℝ × ℝ → ℝ} {v : ℝ} (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hr : ContDiffOn ℝ 3 r D) (hmap : ∀ x ∈ I, (x,v) ∈ D) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 3 (fun u => r (u,v)) I x = partialU D (partialU D (partialU D r)) (x,v) := by
  have h2 : ∀ s ∈ I, iteratedDerivWithin 2 (fun u => r (u,v)) I s = partialU D (partialU D r) (s,v) :=
    fun s hs => secondWithin_horizontalTrace hD hI (hr.of_le (by norm_num)) hmap hs
  have hc : ContDiffOn ℝ 1 (partialU D (partialU D r)) D :=
    contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hr hD) hD
  have hline : HasDerivWithinAt (fun u : ℝ => ((u,v) : ℝ × ℝ)) (1,0) I x := by
    simpa using ((hasDerivAt_id x).prodMk (hasDerivAt_const x v)).hasDerivWithinAt
  have hd := (hc.differentiableOn (by norm_num) _ (hmap x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hmap
  rw [iteratedDerivWithin_succ]
  exact (hd.congr (fun s hs => h2 s hs) (h2 x hx)).derivWithin (hI x hx)

/-- Graph node CTX-STRIP, radius bottom-edge transfer
: canonical rho-t third-partial Holder bounds transfer
to the exact third tangential derivative on any contained horizontal edge. -/
theorem horizontal_third_holder_of_canonical {D A : Set (ℝ × ℝ)} {I : Set ℝ}
    {r : ℝ × ℝ → ℝ} {v γ C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hr : ContDiffOn ℝ 3 r D) (hmap : ∀ x ∈ I, (x,v) ∈ D)
    (hA : ∀ x ∈ I, rhoTMap (x,v) ∈ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hHolder : ∀ i : Fin 4, holderSemi γ A (thirdPartials (rhoTDomain D) (pullbackRhoT r) i) ≤ ENNReal.ofReal C) :
    holderSemi1 γ I (iteratedDerivWithin 3 (fun u => r (u,v)) I) ≤ ENNReal.ofReal C := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [thirdWithin_horizontalTrace hD hI hr hmap hx,thirdWithin_horizontalTrace hD hI hr hmap hy]
  apply (null_third_pair_bound hD hint hr (hmap x hx) (hmap y hy) ?_).1
  intro i
  have hfin := ((hHolder i).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal : (holderSemi γ A (thirdPartials (rhoTDomain D) (pullbackRhoT r) i)).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hHolder i)
  exact (abs_sub_le_holderSemi hfin (hA x hx) (hA y hy)).trans
    (mul_le_mul hreal (Real.rpow_le_rpow (zDist_nonneg _ _) (rhoTMap_horizontal_distance x y v) hγ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)

/-- Graph node CTX-STRIP, old radius edge:
the actual old T2 bound supplies beta Holder control of the third
radius derivative on every contained horizontal bottom edge. -/
theorem ctxStrip_oldRadiusEdge {Λ R a τ α C u₀ u₁ v : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hα : 1/2 ≤ α) (hC : 0 ≤ C)
    (hu₀ : 0 ≤ u₀) (hu : u₀ < u₁) (huv : u₁ ≤ v) (hvτ : v ≤ τ)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    holderSemi1 (α-1/2) (Icc u₀ u₁)
      (iteratedDerivWithin 3 (fun u => r (u,v)) (Icc u₀ u₁)) ≤ ENNReal.ofReal C := by
  let Q := centreTriangle 0 τ
  have hsub : Q ⊆ D := fun _ hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hr : ContDiffOn ℝ 3 r Q := hdev.2.2.2.2.2.1.2.2.2.1.mono hsub
  have hmap : ∀ x ∈ Icc u₀ u₁, (x,v) ∈ Q := fun _ hx =>
    ⟨hu₀.trans hx.1,hx.2.trans huv,hvτ⟩
  apply horizontal_third_holder_of_canonical (A := rhoTDomain Q) (uniqueDiffOn_centreTriangle hτ.1)
    (fun _ hp => mem_closure_interior_centreTriangle hτ.1 hp) (uniqueDiffOn_Icc hu) hr hmap
    (fun x hx => by change rhoTInv (rhoTMap (x,v)) ∈ Q; rw [rhoTInv_rhoTMap]; exact hmap x hx)
    (sub_nonneg.mpr hα) hC
  intro i
  exact ((topTwo_holder_components_le (α := α)).2.2 i).trans hTop

end CriticalCollapse.CextO2
