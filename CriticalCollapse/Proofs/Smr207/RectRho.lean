module

public import CriticalCollapse.Proofs.Smr207.Rect

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 CentreExt Goursat GGGou2 GGGou SmallSet2.Unique

/-- Pointwise `C^m × C^m × C^(m+1)`-type regularity of a radial-time triple at `q`
within the triangle `Δ_J`: `r` of order `m+1`, `ω` and `φ` of order `m`
(the regularity clause of GG-SMR,, at one point). -/
def RegAt (m : ℕ) (t₀ δ : ℝ) (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ))
    (q : ℝ × ℝ) : Prop :=
  ContDiffWithinAt ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) q ∧
    ContDiffWithinAt ℝ m X.2.1 (deltaJ t₀ δ) q ∧ ContDiffWithinAt ℝ m X.2.2 (deltaJ t₀ δ) q

/-- GG-SMR step 2, persistence on one characteristic rectangle
in null coordinates: for `X` in the uniqueness class, `Q` a nondegenerate characteristic
rectangle (any corner and quadrant) inside the off-centre part of the null triangle, whose two
edges through the corner `(u₀, v₀)` carry the regularity `RegAt m`, the pullback of `X`
to null coordinates has `r ∈ C^(m+1)`, `ω, φ ∈ C^m` on all of `Q`. Uses GG-GOU only. -/
theorem rect_regularity {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) {m : ℕ} (hm : 2 ≤ m) {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hQ : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ centreTriangle t₀ (t₀ + δ))
    (hoff : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, p.1 < p.2)
    (hB : ∀ u ∈ uIcc u₀ u₁, RegAt m t₀ δ X (rhoTMap (u, v₀)))
    (hL : ∀ v ∈ uIcc v₀ v₁, RegAt m t₀ δ X (rhoTMap (u₀, v))) :
    ContDiffOn ℝ (m + 1 : ℕ) (toNullField X.1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContDiffOn ℝ m (toNullField X.2.1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      ContDiffOn ℝ m (toNullField X.2.2) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let Xn := toNullFields X
  let Xv : ℝ × ℝ → ℝ × ℝ × ℝ := reducedValues Xn
  have hQud : UniqueDiffOn ℝ Q :=
    uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
      (rectangle_interior_nonempty hu hv)
  have hred := (gtCt14Uniqueness_toReduced hδ hX).restrict hQ hQud
  have hw := hred.toC1Wave hu hv hoff
  have hX2 : ContDiffOn ℝ 2 Xv Q :=
    hred.radiusRegular.prodMk (hred.lapseRegular.prodMk hred.scalarRegular)
  have hXd : DifferentiableOn ℝ Xv Q := hX2.differentiableOn (by norm_num)
  have hr : ∀ p ∈ Q, 0 < (Xv p).1 := fun p hp => hred.radiusPositive p hp (hoff p hp)
  have hA : EqOn (reducedFirst Q true Xn) (vectorU Q Xv) Q := by
    intro p hp
    let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Lw : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let Lf : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h1 := (GtCore148.gt10_project_partials hQud hXd Lr hp).1
    have h2 := (GtCore148.gt10_project_partials hQud hXd Lw hp).1
    have h3 := (GtCore148.gt10_project_partials hQud hXd Lf hp).1
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hBq : EqOn (reducedFirst Q false Xn) (vectorV Q Xv) Q := by
    intro p hp
    let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Lw : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let Lf : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h1 := (GtCore148.gt10_project_partials hQud hXd Lr hp).2
    have h2 := (GtCore148.gt10_project_partials hQud hXd Lw hp).2
    have h3 := (GtCore148.gt10_project_partials hQud hXd Lf hp).2
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hw' : IsC1WaveSolution (-|Λ|) u₀ u₁ v₀ v₁ Xv (vectorU Q Xv) (vectorV Q Xv) :=
    Model2.isC1WaveSolution_congr hw hA hBq
  have hint := isIntegral_of_c1Wave hu hv hX2 hr hw'
  -- edge regularity
  have hmapsB : MapsTo (fun u : ℝ => rhoTMap (u, v₀)) (uIcc u₀ u₁) (deltaJ t₀ δ) := by
    intro u hu'
    exact gtCt14Uniqueness_nullMaps (hQ (show (u, v₀) ∈ Q from ⟨hu', left_mem_uIcc⟩))
  have hmapsL : MapsTo (fun v : ℝ => rhoTMap (u₀, v)) (uIcc v₀ v₁) (deltaJ t₀ δ) := by
    intro v hv'
    exact gtCt14Uniqueness_nullMaps (hQ (show (u₀, v) ∈ Q from ⟨left_mem_uIcc, hv'⟩))
  have hgB : ContDiff ℝ ⊤ (fun u : ℝ => rhoTMap (u, v₀)) := by unfold rhoTMap; fun_prop
  have hgL : ContDiff ℝ ⊤ (fun v : ℝ => rhoTMap (u₀, v)) := by unfold rhoTMap; fun_prop
  have hcomp : ∀ {g : ℝ → ℝ × ℝ} {s : Set ℝ}, ContDiff ℝ ⊤ g → MapsTo g s (deltaJ t₀ δ) →
      ∀ (n : ℕ) (f : ℝ × ℝ → ℝ) (x : ℝ), ContDiffWithinAt ℝ n f (deltaJ t₀ δ) (g x) →
        ContDiffWithinAt ℝ n (fun y => f (g y)) s x := by
    intro g s hg hmaps n f x h
    exact h.comp x (hg.of_le (by exact_mod_cast le_top)).contDiffWithinAt hmaps
  have hmm : (m : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  have hXB : ContDiffOn ℝ m (fun u => Xv (u, v₀)) (uIcc u₀ u₁) := by
    intro u hu'
    obtain ⟨a, b, c⟩ := hB u hu'
    exact (hcomp hgB hmapsB m _ u (a.of_le hmm)).prodMk
      ((hcomp hgB hmapsB m _ u b).prodMk (hcomp hgB hmapsB m _ u c))
  have hXL : ContDiffOn ℝ m (fun v => Xv (u₀, v)) (uIcc v₀ v₁) := by
    intro v hv'
    obtain ⟨a, b, c⟩ := hL v hv'
    exact (hcomp hgL hmapsL m _ v (a.of_le hmm)).prodMk
      ((hcomp hgL hmapsL m _ v b).prodMk (hcomp hgL hmapsL m _ v c))
  have hrB : ContDiffOn ℝ (m + 1 : ℕ) (fun u => (Xv (u, v₀)).1) (uIcc u₀ u₁) := by
    intro u hu'
    exact hcomp hgB hmapsB (m + 1) _ u (hB u hu').1
  have hrL : ContDiffOn ℝ (m + 1 : ℕ) (fun v => (Xv (u₀, v)).1) (uIcc v₀ v₁) := by
    intro v hv'
    exact hcomp hgL hmapsL (m + 1) _ v (hL v hv').1
  obtain ⟨hXm, hrm, -⟩ := ggGou_full hu hv hint hr m hm hXB hXL hrB hrL
  exact ⟨hrm, hXm.snd.fst, hXm.snd.snd⟩

end CriticalCollapse.Smr207
