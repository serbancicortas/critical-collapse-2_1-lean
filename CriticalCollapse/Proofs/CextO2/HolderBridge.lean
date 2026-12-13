module

public import CriticalCollapse.Proofs.CextO2.WordBounds

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol Loc4b ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, conversion of the HOL scalar estimate to the
tracked Z seminorm: a bounded rho and diameter turn
an alpha Holder bound into the required beta plus weighted alpha bound. -/
theorem zSemi_le_holderSemi {α d w : ℝ} {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hd : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ d)
    (hw : ∀ x ∈ S, x.1 ≤ w) :
    zSemi α S f ≤ ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w) * holderSemi α S f := by
  by_cases hfin : holderSemi α S f = ⊤
  · rw [hfin, ENNReal.mul_top (by
      exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1+Real.sqrt d+Real.sqrt w)).ne')]
    exact le_top
  let C := (holderSemi α S f).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hh : holderSemi (α-1/2) S f ≤ ENNReal.ofReal (Real.sqrt d*C) := by
    apply holderSemi_le_ofReal
    intro x hx y hy hxy
    have hz := zDist_pos hxy
    have hsqrt : Real.sqrt (zDist x y) ≤ Real.sqrt d := Real.sqrt_le_sqrt (hd x hx y hy)
    have he : zDist x y ^ α = Real.sqrt (zDist x y) * zDist x y ^ (α-1/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz]
      congr 1
      ring
    calc |f x-f y| ≤ C*zDist x y^α := abs_sub_le_holderSemi hfin hx hy
      _ = C*(Real.sqrt (zDist x y)*zDist x y^(α-1/2)) := by rw [he]
      _ ≤ C*(Real.sqrt d*zDist x y^(α-1/2)) := by gcongr
      _ = _ := by ring
  have hweight : weightedSemi α S f ≤ ENNReal.ofReal (Real.sqrt w*C) := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hz hzρ
    have hρ : 0 ≤ x.1 := by linarith
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt x.1*|f x-f y| ≤ Real.sqrt x.1*(C*zDist x y^α) :=
          mul_le_mul_of_nonneg_left (abs_sub_le_holderSemi hfin hx hy) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt w*(C*zDist x y^α) := by gcongr; exact hw x hx
      _ = _ := by ring
  calc zSemi α S f ≤ ENNReal.ofReal (Real.sqrt d*C) + ENNReal.ofReal (Real.sqrt w*C) :=
        add_le_add hh hweight
    _ = ENNReal.ofReal ((Real.sqrt d+Real.sqrt w)*C) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((1+Real.sqrt d+Real.sqrt w)*C) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ENNReal.ofReal (1+Real.sqrt d+Real.sqrt w) * holderSemi α S f := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

/-- Graph node CTX-STRIP (675,716): the finite maximum
used by topTwo is bounded by a bound for each canonical partial component. -/
theorem ofReal_maxAbsPartials_le {n : ℕ} {v : Fin (n+1) → (ℝ × ℝ → ℝ)}
    {p : ℝ × ℝ} {B : ℝ≥0∞} (hb : ∀ i, ENNReal.ofReal |v i p| ≤ B) :
    ENNReal.ofReal (maxAbsPartials v p) ≤ B := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |v i p|)
  change ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun i => |v i p|)) ≤ B
  rw [he]
  exact hb i

/-- Graph node CTX-STRIP (675,716): the canonical
second partials in topTwo occur among the derivative words in HOL. -/
theorem secondPartial_le_wordSize {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (p : ℝ × ℝ) (i : Fin 3) :
    ENNReal.ofReal |secondPartials S f i p| ≤ pointDerivativeSize 2 S f p := by
  fin_cases i
  · exact le_iSup_of_le ![true,true] (by simp [List.ofFn_succ, pd, secondPartials])
  · exact le_iSup_of_le ![true,false] (by simp [List.ofFn_succ, pd, secondPartials])
  · exact le_iSup_of_le ![false,false] (by simp [List.ofFn_succ, pd, secondPartials])

/-- Graph node CTX-STRIP (675,716): the canonical
third radius partials in topTwo occur among the derivative words in HOL. -/
theorem thirdPartial_le_wordSize {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (p : ℝ × ℝ) (i : Fin 4) :
    ENNReal.ofReal |thirdPartials S f i p| ≤ pointDerivativeSize 3 S f p := by
  fin_cases i
  · exact le_iSup_of_le ![true,true,true] (by simp [List.ofFn_succ, pd, thirdPartials])
  · exact le_iSup_of_le ![true,true,false] (by simp [List.ofFn_succ, pd, thirdPartials])
  · exact le_iSup_of_le ![true,false,false] (by simp [List.ofFn_succ, pd, thirdPartials])
  · exact le_iSup_of_le ![false,false,false] (by simp [List.ofFn_succ, pd, thirdPartials])

/-- Graph node CTX-STRIP (675,716): HOL's complete
second-level interior supremum bounds the supremum part of topTwo. -/
theorem topTwo_sup_le_interiorTwoSup {Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} :
    supNorm (rhoTDomain Q) (fun p =>
      maxAbsPartials (secondPartials (rhoTDomain Q) (pullbackRhoT φ)) p +
      maxAbsPartials (secondPartials (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))) p +
      maxAbsPartials (thirdPartials (rhoTDomain Q) (pullbackRhoT r)) p) ≤
        interiorTwoSup Q Ω r φ := by
  apply iSup₂_le
  intro p hp
  have hn {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) : 0 ≤ maxAbsPartials v p := by
    exact (abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i => |v i p|) (Finset.mem_univ 0))
  change ENNReal.ofReal |maxAbsPartials (secondPartials (rhoTDomain Q) (pullbackRhoT φ)) p +
    maxAbsPartials (secondPartials (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω p)))) p +
    maxAbsPartials (thirdPartials (rhoTDomain Q) (pullbackRhoT r)) p| ≤ _
  rw [abs_of_nonneg (add_nonneg (add_nonneg (hn _) (hn _)) (hn _))]
  have hφ := ofReal_maxAbsPartials_le (fun i => secondPartial_le_wordSize (S := rhoTDomain Q) (f := pullbackRhoT φ) p i)
  have hω := ofReal_maxAbsPartials_le
    (fun i => secondPartial_le_wordSize (S := rhoTDomain Q) (f := pullbackRhoT (fun p => Real.log (Ω p))) p i)
  have hr := ofReal_maxAbsPartials_le (fun i => thirdPartial_le_wordSize (S := rhoTDomain Q) (f := pullbackRhoT r) p i)
  apply le_trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
  exact (add_le_add (add_le_add hφ hω) hr).trans (le_iSup₂_of_le p hp le_rfl)

end CriticalCollapse.CextO2
