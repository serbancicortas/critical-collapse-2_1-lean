module

public import CriticalCollapse.Proofs.Loc4Tame157.Norms
public import CriticalCollapse.Proofs.Loc4Tame157.Regularity

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Finset Abel Loc4 Loc4b GtCt14 Loc4D3 SmallSet2.Unique Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME: the free radial affine term
has zero source seminorm at every order at least two. -/
theorem orderNorm_fst_zero {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {j : ℕ} (hj : 2 ≤ j) : fieldOrderNorm j D (fun p => p.1) = 0 := by
  apply le_antisymm _ (fieldOrderNorm_nonneg _ _ _)
  apply Loc4D2.fieldOrderNorm_le_of_pointwise j D (fun p => p.1) 0 le_rfl
  intro d p hp
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  have he : EqOn (dirD D (coordDir (d (Fin.last (n + 1)))) (fun q => q.1))
      (fun _ => if d (Fin.last (n + 1)) = 0 then (1 : ℝ) else 0) D := by
    intro q hq
    by_cases hd : d (Fin.last (n + 1)) = 0
    · simp only [coordDir, hd, ite_true]
      exact partialU_fst hu hq
    · simp only [coordDir, hd, ite_false]
      exact partialV_fst hu hq
  rw [fieldPartial_succ_right hu contDiffOn_fst hp d,
    fieldPartial_congr_on he (n + 1) hp (Fin.init d)]
  simp only [fieldPartial, iteratedFDerivWithin_succ_const,
    Pi.zero_apply, zero_apply, abs_zero, le_refl]

/-- Graph node LOC4-TAME: LOC4-A in the same exact-order
seminorm as LOC4-D and LOC4-S, without a global extension premise. -/
theorem loc4Tame_freeBound {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) :
    fieldOrderNorm m (deltaJ t₀ δ) (centreA F) ≤ (flatIntervalOrderSemi t₀ δ m F).toReal := by
  have hA := loc4A hδ hF
  have hfinit := flACm3_intervalOrderSemi_ne_top m hδ hF
  have hFnorm : ∀ x ∈ Icc t₀ (t₀ + δ),
      |iteratedDerivWithin m F (Icc t₀ (t₀ + δ)) x| ≤ (flatIntervalOrderSemi t₀ δ m F).toReal := by
    intro x hx
    apply (ENNReal.ofReal_le_iff_le_toReal hfinit).mp
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  apply orderNorm_le_of_mixed (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ)
    hA.1 ENNReal.toReal_nonneg
  intro a b hab p hp
  change |(flatDρ (flatTriangle t₀ δ))^[a]
    ((flatDt (flatTriangle t₀ δ))^[b] (fun q => flatA F q.2 q.1)) p| ≤ _
  rw [hA.2.1 a b (by omega) p hp, hab]
  exact flACm3_weighted_average_bound hFnorm a p hp

/-- Graph node LOC4-TAME, Step 5 before substitution:
the three landed operator estimates give the source's precise assembled bound. -/
theorem loc4Tame_operatorBound {Λ t₀ δ κ : ℝ} {m : ℕ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hm : 3 ≤ m)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ)))
    (hκ : (flatIntervalOrderSemi t₀ δ m F).toReal ≤ κ)
    (hHr : ContDiffOn ℝ m (radiusSource Λ X) (deltaJ t₀ δ))
    (hHw : ContDiffOn ℝ (m - 1 : ℕ) (lapseSource Λ t₀ δ X) (deltaJ t₀ δ))
    (hN : ContDiffOn ℝ (m - 1 : ℕ) (scalarSource t₀ δ X) (deltaJ t₀ δ)) :
    topTripleNorm m (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      (((m + 1) / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 1) (deltaJ t₀ δ) (radiusSource Λ X) +
      (δ / 2) * fieldOrderNorm m (deltaJ t₀ δ) (radiusSource Λ X) +
      ((m / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) +
      (δ / 2) * fieldOrderNorm (m - 1) (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) + κ +
      (3 / 2 : ℝ) ^ (m / 2) *
        (((m / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (deltaJ t₀ δ) (scalarSource t₀ δ X) +
          (2 / 3) * δ * fieldOrderNorm (m - 1) (deltaJ t₀ δ) (scalarSource t₀ δ X)) := by
  let D := deltaJ t₀ δ
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hHr' : ContDiffOn ℝ (m + 1 - 1 : ℕ) (radiusSource Λ X) (sideTriangle t₀ δ) := by
    simpa only [Nat.add_sub_cancel, sideTriangle, deltaJ] using hHr
  have hd := Loc4D3.loc4D hδ (by omega : 2 ≤ m + 1) hHr'
  have hw := Loc4D3.loc4D hδ (by omega : 2 ≤ m) hHw
  have hs := SmallSet2.loc4S_topNorm hδ (by omega : 2 ≤ m) hN
  have hradius := orderNorm_add_le hc hu (contDiffOn_fst : ContDiffOn ℝ (m + 1 : ℕ) (fun p => p.1) D) hd.1
  rw [orderNorm_fst_zero hu (by omega : 2 ≤ m + 1), zero_add] at hradius
  have hscalar := orderNorm_add_le hc hu (loc4A hδ hF).1
    (SmallSet2.loc4S_regularity hδ (by omega : 2 ≤ m) hN)
  have hA := (loc4Tame_freeBound hδ hF).trans hκ
  change fieldOrderNorm m D (fun p : ℝ × ℝ => flatA F p.2 p.1) ≤ κ at hA
  have hdtop := hd.2.2.2.2
  rw [show m + 1 - 2 = m - 1 by omega, Nat.add_sub_cancel] at hdtop
  have hwtop := hw.2.2.2.2
  dsimp only [topTripleNorm, gtCt14Map]
  simp only [D, sideTriangle, deltaJ, centreA] at hdtop hwtop hs hradius hscalar hA ⊢
  linarith

end CriticalCollapse.Loc4Tame157
