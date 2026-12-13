module

public import CriticalCollapse.Proofs.CextO2.OldRadius

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO ZClass DoubleNull
open scoped ENNReal

/-- Graph node CTX-STRIP, old-triangle top supremum
(719): T2 bounds every canonical top partial of all
three fields pointwise, without replacing the summed supremum convention. -/
theorem topTwo_point_abs_bounds {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    {α C : ℝ} (hC : 0 ≤ C) (hTop : topTwo α S ω r φ ≤ ENNReal.ofReal C)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    (∀ i : Fin 3, |secondPartials S φ i p| ≤ C) ∧
    (∀ i : Fin 3, |secondPartials S ω i p| ≤ C) ∧
    (∀ i : Fin 4, |thirdPartials S r i p| ≤ C) := by
  have hn {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) : 0 ≤ maxAbsPartials v p :=
    (abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i => |v i p|) (Finset.mem_univ 0))
  have hsum : maxAbsPartials (secondPartials S φ) p+maxAbsPartials (secondPartials S ω) p+
      maxAbsPartials (thirdPartials S r) p ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    have hs : ZClass.supNorm S (fun p => maxAbsPartials (secondPartials S φ) p+
        maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p) ≤ topTwo α S ω r φ :=
      le_self_add.trans (le_self_add.trans le_self_add)
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ((le_iSup₂_of_le p hp le_rfl).trans (hs.trans hTop))
  refine ⟨?_,?_,?_⟩
  · intro i
    have hi := Finset.le_sup' (fun i => |secondPartials S φ i p|) (Finset.mem_univ i)
    change |secondPartials S φ i p| ≤ maxAbsPartials (secondPartials S φ) p at hi
    linarith [hn (secondPartials S ω),hn (thirdPartials S r)]
  · intro i
    have hi := Finset.le_sup' (fun i => |secondPartials S ω i p|) (Finset.mem_univ i)
    change |secondPartials S ω i p| ≤ maxAbsPartials (secondPartials S ω) p at hi
    linarith [hn (secondPartials S φ),hn (thirdPartials S r)]
  · intro i
    have hi := Finset.le_sup' (fun i => |thirdPartials S r i p|) (Finset.mem_univ i)
    change |thirdPartials S r i p| ≤ maxAbsPartials (thirdPartials S r) p at hi
    linarith [hn (secondPartials S φ),hn (secondPartials S ω)]

/-- Graph node CTX-STRIP, second null supremum conversion
: the inverse coordinate coefficients have total
absolute size one for either pure second null derivative. -/
theorem null_second_abs_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D)
    (h : ∀ i : Fin 3, |secondPartials (rhoTDomain D) (pullbackRhoT f) i (rhoTMap p)| ≤ C) :
    |partialU D (partialU D f) p| ≤ C ∧ |partialV D (partialV D f) p| ≤ C := by
  obtain ⟨hu,hv⟩ := null_second_pullback_formula hD hint hf hp
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  rw [hu,hv]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Graph node CTX-STRIP, third null supremum conversion
: the inverse binomial coefficients have total
absolute size one for either pure third null radius derivative. -/
theorem null_third_abs_bound {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {C : ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) {p : ℝ × ℝ} (hp : p ∈ D)
    (h : ∀ i : Fin 4, |thirdPartials (rhoTDomain D) (pullbackRhoT r) i (rhoTMap p)| ≤ C) :
    |partialU D (partialU D (partialU D r)) p| ≤ C ∧
    |partialV D (partialV D (partialV D r)) p| ≤ C := by
  obtain ⟨hu,hv⟩ := null_third_pullback_formula hD hint hr hp
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  rw [hu,hv]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Graph node CTX-STRIP, complete old-edge supremum input
: the three actual tangential edge suprema are
bounded by 3C when the old triangle's actual T2 is bounded by C. -/
theorem ctxStrip_oldEdgeSup {Λ R a τ α C u₀ u₁ v : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hC : 0 ≤ C)
    (hu₀ : 0 ≤ u₀) (hu : u₀ < u₁) (huv : u₁ ≤ v) (hvτ : v ≤ τ)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v)) (Icc u₀ u₁))+
    supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,v))) (Icc u₀ u₁))+
    supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 3 (fun u => r (u,v)) (Icc u₀ u₁)) ≤ ENNReal.ofReal (3*C) := by
  let Q := centreTriangle 0 τ
  have hsub : Q ⊆ D := fun _ hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hQ := uniqueDiffOn_centreTriangle hτ.1
  have hint : Q ⊆ closure (interior Q) := fun _ hp => mem_closure_interior_centreTriangle hτ.1 hp
  have hφ := hs.2.2.2.2.1.mono hsub
  have hω := (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub
  have hr := hs.2.2.2.1.mono hsub
  have hI := uniqueDiffOn_Icc hu
  have hmap : ∀ x ∈ Icc u₀ u₁, (x,v) ∈ Q := fun _ hx => ⟨hu₀.trans hx.1,hx.2.trans huv,hvτ⟩
  have hvals : ∀ x ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v)) (Icc u₀ u₁) x| ≤ C ∧
      |iteratedDerivWithin 2 (fun u => Real.log (Ω (u,v))) (Icc u₀ u₁) x| ≤ C ∧
      |iteratedDerivWithin 3 (fun u => r (u,v)) (Icc u₀ u₁) x| ≤ C := by
    intro x hx
    have hchart : rhoTMap (x,v) ∈ rhoTDomain Q := by
      change rhoTInv (rhoTMap (x,v)) ∈ Q
      rw [rhoTInv_rhoTMap]
      exact hmap x hx
    have hp := topTwo_point_abs_bounds hC hTop hchart
    rw [secondWithin_horizontalTrace hQ hI hφ hmap hx,
      secondWithin_horizontalTrace hQ hI hω hmap hx,thirdWithin_horizontalTrace hQ hI hr hmap hx]
    exact ⟨(null_second_abs_bound hQ hint hφ (hmap x hx) hp.1).1,
      (null_second_abs_bound hQ hint hω (hmap x hx) hp.2.1).1,
      (null_third_abs_bound hQ hint hr (hmap x hx) hp.2.2).1⟩
  have hS1 : supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v)) (Icc u₀ u₁)) ≤ ENNReal.ofReal C :=
    iSup₂_le (fun x hx => ENNReal.ofReal_le_ofReal (hvals x hx).1)
  have hS2 : supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,v))) (Icc u₀ u₁)) ≤ ENNReal.ofReal C :=
    iSup₂_le (fun x hx => ENNReal.ofReal_le_ofReal (hvals x hx).2.1)
  have hS3 : supNorm1 (Icc u₀ u₁) (iteratedDerivWithin 3 (fun u => r (u,v)) (Icc u₀ u₁)) ≤ ENNReal.ofReal C :=
    iSup₂_le (fun x hx => ENNReal.ofReal_le_ofReal (hvals x hx).2.2)
  apply (add_le_add (add_le_add hS1 hS2) hS3).trans
  rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_add (add_nonneg hC hC) hC]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end CriticalCollapse.CextO2
