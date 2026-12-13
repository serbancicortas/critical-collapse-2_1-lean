module

public import CriticalCollapse.Proofs.CentreExt.Level1Finite

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology ZClass
open scoped ENNReal

/-- The second partials `(rho rho, rho t, t t)` in the tracked quantity top_2.
Here the fields and carrier are already in (rho,t) coordinates;
the two frozen partials therefore denote the rho and t directions. -/
noncomputable def secondPartials (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Fin 3 → (ℝ × ℝ → ℝ) :=
  ![partialU Ω (partialU Ω f), partialU Ω (partialV Ω f), partialV Ω (partialV Ω f)]

/-- The third partials `(rho rho rho, rho rho t, rho t t, t t t)` of the radius
in top_2,, with derivatives within the named (rho,t) carrier. -/
noncomputable def thirdPartials (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Fin 4 → (ℝ × ℝ → ℝ) :=
  ![partialU Ω (partialU Ω (partialU Ω f)), partialU Ω (partialU Ω (partialV Ω f)),
    partialU Ω (partialV Ω (partialV Ω f)), partialV Ω (partialV Ω (partialV Ω f))]

/-- The source's pointwise maximum of a finite tuple of scalar partials,
, used inside the top_2 sup term at L675. -/
noncomputable def maxAbsPartials {n : ℕ} (v : Fin (n + 1) → (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |v i p|)

/-- The missing unfrozen carrier top_2 of, with the partial-component
max convention L69: sup(|partial^2 phi|+|partial^2 omega|+|partial^3 r|), plus
max of the three Z seminorms of partial^2 phi, and max of the beta seminorms of
partial^2 omega and partial^3 r. All distances and the rho weight reuse ZClass.
The arguments omega,r,phi are fields in the (rho,t) chart, as for CentreExt.topOne. -/
noncomputable def topTwo (α : ℝ) (Ω : Set (ℝ × ℝ)) (ω r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  supNorm Ω (fun p => maxAbsPartials (secondPartials Ω φ) p +
    maxAbsPartials (secondPartials Ω ω) p + maxAbsPartials (thirdPartials Ω r) p) +
  (⨆ i : Fin 3, zSemi α Ω (secondPartials Ω φ i)) +
  (⨆ i : Fin 3, holderSemi (α - 1 / 2) Ω (secondPartials Ω ω i)) +
  (⨆ i : Fin 4, holderSemi (α - 1 / 2) Ω (thirdPartials Ω r i))

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752, GT-CT-X L66,L675):
finite top_2 gives a finite unweighted beta seminorm for every top scalar partial,
including the scalar field whose tracked seminorm also has a weighted part. -/
theorem topTwo_unweighted_components {α : ℝ} {Ω : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    (h : topTwo α Ω ω r φ < ⊤) :
    (∀ i : Fin 3, holderSemi (α - 1 / 2) Ω (secondPartials Ω φ i) < ⊤) ∧
    (∀ i : Fin 3, holderSemi (α - 1 / 2) Ω (secondPartials Ω ω i) < ⊤) ∧
    (∀ i : Fin 4, holderSemi (α - 1 / 2) Ω (thirdPartials Ω r i) < ⊤) := by
  unfold topTwo at h
  obtain ⟨h012, h3⟩ := ENNReal.add_lt_top.mp h
  obtain ⟨h01, h2⟩ := ENNReal.add_lt_top.mp h012
  obtain ⟨_, h1⟩ := ENNReal.add_lt_top.mp h01
  refine ⟨fun i => ?_, fun i => (le_iSup _ i).trans_lt h2, fun i => (le_iSup _ i).trans_lt h3⟩
  exact (le_self_add.trans (le_iSup (fun j : Fin 3 => zSemi α Ω (secondPartials Ω φ j)) i)).trans_lt h1

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): the source Euclidean
rho-t distance is bounded by twice the product distance used by Mathlib's calculus. -/
theorem zDist_le_twice_dist (x y : ℝ × ℝ) : zDist x y ≤ 2 * dist x y := by
  have h1 : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  unfold zDist
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hs1 := (sq_le_sq₀ (abs_nonneg (x.1 - y.1)) (dist_nonneg (x := x) (y := y))).2 h1
  have hs2 := (sq_le_sq₀ (abs_nonneg (x.2 - y.2)) (dist_nonneg (x := x) (y := y))).2 h2
  rw [sq_abs] at hs1 hs2
  nlinarith [sq_nonneg (dist x y)]

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): finite positive-exponent
source Holder seminorm implies uniform continuity, also at rho=0. This uses its
unweighted part, so no singular weight is inverted at the centre. -/
theorem uniformContinuousOn_of_holderSemi {β : ℝ} {Ω : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hβ : 0 < β) (hf : holderSemi β Ω f < ⊤) :
    UniformContinuousOn f Ω := by
  let C := (holderSemi β Ω f).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hc : ContinuousAt (fun d : ℝ => C * (2 * d) ^ β) 0 :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).rpow_const (Or.inr hβ.le))
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hb := hd (x := dist x y) (by simpa using hxy)
  have hn : 0 ≤ C * (2 * dist x y) ^ β := by positivity
  simp only [mul_zero, Real.zero_rpow hβ.ne', mul_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg hn] at hb
  rw [Real.dist_eq]
  exact (abs_sub_le_holderSemi hf.ne hx hy).trans_lt
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zDist_nonneg x y)
      (zDist_le_twice_dist x y) hβ.le) hC).trans_lt hb)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): all highest scalar
partial components controlled by top_2 are uniformly continuous on the whole carrier. -/
theorem topTwo_uniformContinuous_components {α : ℝ} {Ω : Set (ℝ × ℝ)}
    {ω r φ : ℝ × ℝ → ℝ} (hα : 1 / 2 < α) (h : topTwo α Ω ω r φ < ⊤) :
    (∀ i : Fin 3, UniformContinuousOn (secondPartials Ω φ i) Ω) ∧
    (∀ i : Fin 3, UniformContinuousOn (secondPartials Ω ω i) Ω) ∧
    (∀ i : Fin 4, UniformContinuousOn (thirdPartials Ω r i) Ω) := by
  obtain ⟨hφ, hω, hr⟩ := topTwo_unweighted_components h
  have hβ : 0 < α - 1 / 2 := by linarith
  exact ⟨fun i => uniformContinuousOn_of_holderSemi hβ (hφ i),
    fun i => uniformContinuousOn_of_holderSemi hβ (hω i),
    fun i => uniformContinuousOn_of_holderSemi hβ (hr i)⟩

end CriticalCollapse.CextO
