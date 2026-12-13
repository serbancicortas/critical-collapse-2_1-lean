module

public import CriticalCollapse.Proofs.CextO2.NullSecond
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol ZClass DoubleNull
open scoped ENNReal

/-- Graph node CTX-STRIP, bottom-edge calculus:
the second tangential derivative of a horizontal trace is the actual
within-domain pure u partial, including both closed-edge endpoints. -/
theorem secondWithin_horizontalTrace {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v : ℝ} (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hmap : ∀ x ∈ I, (x,v) ∈ D) {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin 2 (fun u => f (u,v)) I x = partialU D (partialU D f) (x,v) := by
  have hline (s : ℝ) : HasDerivWithinAt (fun u : ℝ => ((u,v) : ℝ × ℝ)) (1,0) I s := by
    simpa using ((hasDerivAt_id s).prodMk (hasDerivAt_const s v)).hasDerivWithinAt
  have hd : ∀ s ∈ I, HasDerivWithinAt (fun u => f (u,v)) (partialU D f (s,v)) I s :=
    fun s hs => (hf.differentiableOn (by norm_num) _ (hmap s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s (hline s) hmap
  have he : ∀ s ∈ I, derivWithin (fun u => f (u,v)) I s = partialU D f (s,v) :=
    fun s hs => (hd s hs).derivWithin (hI s hs)
  have hpf := (contDiffOn_partialU (n := 1) hf hD).differentiableOn (by norm_num)
  have hdd := (hpf _ (hmap x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x (hline x) hmap
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,partialU] using
    (hdd.congr (fun s hs => he s hs) (he x hx)).derivWithin (hI x hx)

/-- Graph node CTX-STRIP, bottom-edge distance (719):
the rho-t Euclidean distance along a horizontal null edge is at most
its one-dimensional edge distance. -/
theorem rhoTMap_horizontal_distance (x y v : ℝ) :
    zDist (rhoTMap (x,v)) (rhoTMap (y,v)) ≤ |x-y| := by
  have he : zDist (rhoTMap (x,v)) (rhoTMap (y,v))^2 = (x-y)^2/2 := by
    rw [zDist_sq]
    simp only [rhoTMap]
    ring
  nlinarith [zDist_nonneg (rhoTMap (x,v)) (rhoTMap (y,v)),abs_nonneg (x-y),sq_abs (x-y)]

/-- Graph node CTX-STRIP, bottom-edge transfer:
canonical rho-t second-partial Holder bounds transfer to the exact
second tangential derivative on any contained horizontal closed edge. -/
theorem horizontal_second_holder_of_canonical {D A : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v γ C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D)) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hmap : ∀ x ∈ I, (x,v) ∈ D)
    (hA : ∀ x ∈ I, rhoTMap (x,v) ∈ A) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hHolder : ∀ i : Fin 3, holderSemi γ A (secondPartials (rhoTDomain D) (pullbackRhoT f) i) ≤ ENNReal.ofReal C) :
    holderSemi1 γ I (iteratedDerivWithin 2 (fun u => f (u,v)) I) ≤ ENNReal.ofReal C := by
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [secondWithin_horizontalTrace hD hI hf hmap hx,secondWithin_horizontalTrace hD hI hf hmap hy]
  apply (null_second_pair_bound hD hint hf (hmap x hx) (hmap y hy) ?_).1
  intro i
  have hfin := ((hHolder i).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal : (holderSemi γ A (secondPartials (rhoTDomain D) (pullbackRhoT f) i)).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hHolder i)
  exact (abs_sub_le_holderSemi hfin (hA x hx) (hA y hy)).trans
    (mul_le_mul hreal (Real.rpow_le_rpow (zDist_nonneg _ _) (rhoTMap_horizontal_distance x y v) hγ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)

/-- Graph node CTX-STRIP, old scalar edge: the
actual T2 bound on the old triangle gives the required alpha Holder
second scalar derivative on every bottom edge a null gap delta from Gamma. -/
theorem ctxStrip_oldScalarEdge {Λ R a τ α δ C u₀ u₁ v : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hu₀ : 0 ≤ u₀) (hu : u₀ < u₁) (hgap : u₁+δ ≤ v) (hvτ : v ≤ τ)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v)) (Icc u₀ u₁)) ≤
      ENNReal.ofReal (((δ/2)^(-(1/2:ℝ))+4*(δ/2)^(-α))*C) := by
  let Q := centreTriangle 0 τ
  let S := rhoTDomain Q
  let A : Set (ℝ × ℝ) := {q | q ∈ S ∧ δ/2 ≤ q.1}
  have hsub : Q ⊆ D := fun _ hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hmap : ∀ x ∈ Icc u₀ u₁, (x,v) ∈ Q := fun _ hx =>
    ⟨hu₀.trans hx.1,by linarith [hx.2],hvτ⟩
  have hA : ∀ x ∈ Icc u₀ u₁, rhoTMap (x,v) ∈ A := by
    intro x hx
    constructor
    · change rhoTInv (rhoTMap (x,v)) ∈ Q
      rw [rhoTInv_rhoTMap]
      exact hmap x hx
    · change δ/2 ≤ (v-x)/2
      linarith [hx.2]
  apply horizontal_second_holder_of_canonical (uniqueDiffOn_centreTriangle hτ.1)
    (fun _ hp => mem_closure_interior_centreTriangle hτ.1 hp) (uniqueDiffOn_Icc hu)
    (hdev.2.2.2.2.2.1.2.2.2.2.1.mono hsub) hmap hA hα0 (by positivity)
  intro i
  exact topTwo_scalar_holder_away (fun _ hp => hp.1) (by linarith) hα0 hα1
    (fun _ hp => hp.2) hC hTop i

/-- Graph node CTX-STRIP, old log-lapse edge:
the old T2 bound directly supplies the required beta Holder second
log-lapse derivative on every contained bottom edge. -/
theorem ctxStrip_oldLogLapseEdge {Λ R a τ α C u₀ u₁ v : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hα : 1/2 ≤ α) (hC : 0 ≤ C)
    (hu₀ : 0 ≤ u₀) (hu : u₀ < u₁) (huv : u₁ ≤ v) (hvτ : v ≤ τ)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    holderSemi1 (α-1/2) (Icc u₀ u₁)
      (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,v))) (Icc u₀ u₁)) ≤ ENNReal.ofReal C := by
  let Q := centreTriangle 0 τ
  have hsub : Q ⊆ D := fun _ hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hω : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) Q :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub
  have hmap : ∀ x ∈ Icc u₀ u₁, (x,v) ∈ Q := fun _ hx =>
    ⟨hu₀.trans hx.1,hx.2.trans huv,hvτ⟩
  apply horizontal_second_holder_of_canonical (A := rhoTDomain Q) (uniqueDiffOn_centreTriangle hτ.1)
    (fun _ hp => mem_closure_interior_centreTriangle hτ.1 hp) (uniqueDiffOn_Icc hu) hω hmap
    (fun x hx => by change rhoTInv (rhoTMap (x,v)) ∈ Q; rw [rhoTInv_rhoTMap]; exact hmap x hx)
    (sub_nonneg.mpr hα) hC
  intro i
  exact ((topTwo_holder_components_le (α := α)).2.1 i).trans hTop

end CriticalCollapse.CextO2
