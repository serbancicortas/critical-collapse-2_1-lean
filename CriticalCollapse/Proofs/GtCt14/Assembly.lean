module

public import CriticalCollapse.Proofs.GtCt14.Uniqueness
public import CriticalCollapse.Proofs.GtCt14.FixedPoint
public import CriticalCollapse.Proofs.GtCt14.Constraints
public import CriticalCollapse.Proofs.GtCt14.Radius

/-!
# GT-CT-14: regularity of `Φ` and assembly of the clauses around a fixed point

. `gtCt14Map_regular` is the regularity half of step 4 (invariance):
`Φ` maps `C³ × C² × C²(Δ_J)` (with `R > 0`) into itself. `gtCt14_of_fixedPoint` collects, for a
fixed point of `Φ`, every non-quantitative clause of the GT-CT-14 conclusion that is proved in this
directory: it is a solution with the centre data, it is the unique one, it satisfies (Ray u/v),
`m = 0` on `Γ`, RC, and `r ≥ ρ/2` under the ball bound. The existence of such a fixed point
(steps 1, 4, 5: Banach on the ball `𝔅`) is NOT proved here.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b SideS3 S0R Flat CentreExt SmallSet2.Unique

/-- with GT-CT-D1, GT-CT-S0 and FL-A: for `F ∈ C²(J)` and
`X ∈ C³ × C² × C²(Δ_J)` with `R = r/ρ > 0`, `Φ(X) ∈ C³ × C² × C²(Δ_J)`. -/
theorem gtCt14Map_regular {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) :
    ContDiffOn ℝ 3 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 2 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have hw1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hfU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hfV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hHr : ContDiffOn ℝ 2 (radiusSource Λ X) D := (contDiffOn_const.mul hω.exp).mul hr2
  have hHw : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    ((hfV.pow 2).sub (hfU.pow 2)).add (contDiffOn_const.mul hw1.exp)
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 hr).1
  have hR1 : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) D := hR.of_le (by norm_num)
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hN : ContDiffOn ℝ 1 (scalarSource t₀ δ X) D :=
    (hR1.inv (fun p hp => (hRpos p hp).ne')).mul
      (((hRU.neg).mul hfU).add (hRV.mul hfV))
  have d1 := (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast hHr)).1
  have d2 := (gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast hHw)).1
  have s := (gtCtS0_epd_positiveWidth hδ hN).1
  have a := (centreA_props hδ hF).1
  refine ⟨?_, ?_, ?_⟩
  · have hd : ContDiffOn ℝ 3 (sideD (radiusSource Λ X)) D := by exact_mod_cast d1
    exact (contDiffOn_fst.add hd)
  · exact_mod_cast d2
  · exact a.add s

/-- Assembly ( and steps 6, 8): for `Λ < 0`, `F ∈ C²(J)` and a
fixed point `X = Φ(X)` on `Δ_J` with `X ∈ C³ × C² × C²(Δ_J)` and `R > 0`:
(a) `X` solves (ρt 1)–(ρt 3) with the centre data (`X ∈ classUJ`);
(b) every solution in `classUJ` coincides with `X` on `Δ_J`;
(c) (Ray u), (Ray v) on the closed null triangle, `m = 0` on `Γ`, `r > 0` off `Γ` (RC);
(d) `r ≥ ρ/2` on `Δ_J` whenever `|∂_ρ³ r| ≤ M` on `Δ_J` and `Mδ² ≤ 2`. -/
theorem gtCt14_of_fixedPoint {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hfix : EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) :
    X ∈ classUJ Λ F t₀ δ ∧
    (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) ∧
    ((∀ p ∈ centreTriangle t₀ (t₀+δ),
        GT03.constraintU (centreTriangle t₀ (t₀+δ)) (fun q => Real.exp (toNullField X.2.1 q))
          (toNullField X.1) (toNullField X.2.2) p = 0 ∧
        GT03.constraintV (centreTriangle t₀ (t₀+δ)) (fun q => Real.exp (toNullField X.2.1 q))
          (toNullField X.1) (toNullField X.2.2) p = 0) ∧
      (∀ t ∈ Icc t₀ (t₀+δ), hawkingMass Λ (centreTriangle t₀ (t₀+δ))
        (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (t, t) = 0) ∧
      (∀ p ∈ centreTriangle t₀ (t₀+δ), p.1 < p.2 → 0 < toNullField X.1 p)) ∧
    (∀ M : ℝ, (∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1)) p| ≤ M) →
      M * δ ^ 2 ≤ 2 → ∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ X.1 p) := by
  have hX := gtCt14_fixedPoint_mem_classUJ hδ hF hr hω hφ hRpos hfix
  refine ⟨hX, fun Y hY => gtCt14_uniqueness hδ hY hX, gtCt14_constraints hΛ hδ hX, ?_⟩
  intro M hM hMδ p hp
  exact gtCt14_radius_ge_half hδ hX hM hMδ hp

end CriticalCollapse.GtCt14
