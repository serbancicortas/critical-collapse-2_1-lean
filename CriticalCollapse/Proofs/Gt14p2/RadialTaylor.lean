module

public import CriticalCollapse.Proofs.Gt14p2.CentreJets

@[expose] public section

namespace CriticalCollapse.GT14p2

open Set DoubleNull CentreExt

/-- The radial line in (`u=t-ρ`, `v=t+ρ`). -/
def radialLine (t s : ℝ) : ℝ × ℝ := (t-s,t+s)

/-- Graph node GT-14p#constraints-and-rc:
the radial line has constant first derivative and vanishing higher derivatives. -/
theorem gt14p_radialLine_derivatives {a b t : ℝ} (hab : a < b) :
    EqOn (derivWithin (radialLine t) (Icc a b)) (fun _ => ((-1 : ℝ), (1 : ℝ))) (Icc a b) ∧
    EqOn (iteratedDerivWithin 2 (radialLine t) (Icc a b)) (fun _ => 0) (Icc a b) ∧
    EqOn (iteratedDerivWithin 3 (radialLine t) (Icc a b)) (fun _ => 0) (Icc a b) := by
  have h1 : EqOn (derivWithin (radialLine t) (Icc a b))
      (fun _ => ((-1 : ℝ), (1 : ℝ))) (Icc a b) := by
    intro s hs
    change derivWithin (fun x : ℝ => (t-x,t+x)) (Icc a b) s = (-1,1)
    simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).prodMk
      ((hasDerivAt_const s t).add (hasDerivAt_id s))).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab s hs)
  have h2 : EqOn (iteratedDerivWithin 2 (radialLine t) (Icc a b)) (fun _ => 0) (Icc a b) := by
    intro s hs
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr h1 (h1 hs), derivWithin_fun_const]
    rfl
  refine ⟨h1, h2, ?_⟩
  intro s hs
  rw [show (3 : ℕ) = 2+1 from rfl, iteratedDerivWithin_succ,
    derivWithin_congr h2 (h2 hs), derivWithin_fun_const]
  rfl

/-- Graph node GT-14p#constraints-and-rc:
the first derivative along a radial line is the difference of the null partials. -/
theorem gt14p_radial_first_derivative {a b t : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hf : DifferentiableOn ℝ f D)
    (hm : MapsTo (radialLine t) (Icc a b) D) {s : ℝ} (hs : s ∈ Icc a b) :
    derivWithin (f ∘ radialLine t) (Icc a b) s =
      partialV D f (radialLine t s) - partialU D f (radialLine t s) := by
  have hl : HasDerivWithinAt (radialLine t) ((-1 : ℝ),(1 : ℝ)) (Icc a b) s := by
    change HasDerivWithinAt (fun x : ℝ => (t-x,t+x)) (-1,1) (Icc a b) s
    simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).prodMk
      ((hasDerivAt_const s t).add (hasDerivAt_id s))).hasDerivWithinAt (s := Icc a b)
  have hc := (hf _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hm
  rw [hc.derivWithin (uniqueDiffOn_Icc hab s hs), clm_apply_pair]
  simp only [partialU, partialV]
  ring

/-- Graph node GT-14p#constraints-and-rc:
second radial derivatives evaluate the second derivative tensor on the radial vector. -/
theorem gt14p_radial_second_derivative {a b t : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hm : MapsTo (radialLine t) (Icc a b) D) {s : ℝ} (hs : s ∈ Icc a b) :
    iteratedDerivWithin 2 (f ∘ radialLine t) (Icc a b) s =
      iteratedFDerivWithin ℝ 2 f D (radialLine t s) (fun _ => ((-1 : ℝ),(1 : ℝ))) := by
  have hl : ContDiff ℝ 2 (radialLine t) := by unfold radialLine; fun_prop
  have he := iteratedDerivWithin_vcomp_two (hf _ (hm hs)) (hl.contDiffWithinAt)
    hD (uniqueDiffOn_Icc hab) hs hm
  obtain ⟨h1,h2,_⟩ := gt14p_radialLine_derivatives (t := t) hab
  rw [h1 hs, h2 hs] at he
  simpa using he

/-- Graph node GT-14p#constraints-and-rc:
third radial derivatives are the third derivative tensor evaluated on `(-1,1)` three times. -/
theorem gt14p_radial_third_derivative {a b t : ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hm : MapsTo (radialLine t) (Icc a b) D) {s : ℝ} (hs : s ∈ Icc a b) :
    iteratedDerivWithin 3 (f ∘ radialLine t) (Icc a b) s =
      iteratedFDerivWithin ℝ 3 f D (radialLine t s) (fun _ => ((-1 : ℝ),(1 : ℝ))) := by
  have hl : ContDiff ℝ 3 (radialLine t) := by unfold radialLine; fun_prop
  have he := iteratedDerivWithin_vcomp_three (hf _ (hm hs)) (hl.contDiffWithinAt)
    hD (uniqueDiffOn_Icc hab) hs hm
  obtain ⟨h1,h2,h3⟩ := gt14p_radialLine_derivatives (t := t) hab
  rw [h1 hs, h2 hs, h3 hs] at he
  have h20 : iteratedFDerivWithin ℝ 2 f D (radialLine t s) ![0, ((-1 : ℝ),1)] = 0 :=
    ContinuousMultilinearMap.map_coord_zero _ 0 rfl
  have h21 : iteratedFDerivWithin ℝ 2 f D (radialLine t s) ![((-1 : ℝ),1), 0] = 0 :=
    ContinuousMultilinearMap.map_coord_zero _ 1 rfl
  simpa [h20, h21] using he

/-- Graph node GT-14p#constraints-and-rc:
expanding a radial tensor evaluation into null-coordinate components costs at most `2^n`. -/
theorem gt14p_radial_tensor_bound {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) {M : ℝ}
    (hM : ∀ d : Fin n → Fin 2,
      |T (fun i => if d i = 0 then (1,0) else (0,1))| ≤ M) :
    |T (fun _ => ((-1 : ℝ),(1 : ℝ)))| ≤ 2^n * M := by
  have he (d : Fin n → Fin 2) :
      |T (fun i => if d i = (0 : Fin 2) then ((-1 : ℝ),0) else (0,1))| ≤ M := by
    have hv : (fun i => if d i = (0 : Fin 2) then ((-1 : ℝ),0) else (0,1)) =
        (fun i => (if d i = 0 then (-1 : ℝ) else 1) •
          (if d i = 0 then ((1 : ℝ),(0 : ℝ)) else ((0 : ℝ),(1 : ℝ)))) := by
      funext i
      split <;> simp_all
    rw [hv, T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
    have ha : ∀ i, |if d i = (0 : Fin 2) then (-1 : ℝ) else 1| = 1 := by
      intro i; split <;> norm_num
    simp_rw [ha]
    simpa using hM d
  have hx := T.map_sum (fun (_ : Fin n) (j : Fin 2) =>
    if j = 0 then ((-1 : ℝ),0) else (0,1))
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Prod.mk_add_mk,
    add_zero, zero_add] at hx
  rw [hx]
  calc
    |∑ d : Fin n → Fin 2, T (fun i => if d i = 0 then ((-1 : ℝ),0) else (0,1))| ≤
        ∑ d : Fin n → Fin 2, |T (fun i => if d i = 0 then ((-1 : ℝ),0) else (0,1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d : Fin n → Fin 2, M := Finset.sum_le_sum (fun d _ => he d)
    _ = 2^n * M := by simp

/-- Graph node GT-14p#constraints-and-rc:
the second radial tensor evaluation equals the usual four null second partials. -/
theorem gt14p_radial_second_tensor {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    iteratedFDerivWithin ℝ 2 f D p (fun _ => ((-1 : ℝ),(1 : ℝ))) =
      partialV D (partialV D f) p - partialV D (partialU D f) p -
        (partialU D (partialV D f) p - partialU D (partialU D f) p) := by
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f D) D p :=
    ((hf.fderivWithin hD (by norm_num) : ContDiffOn ℝ 1 (fderivWithin ℝ f D) D).differentiableOn
      (by norm_num)) p hp
  have he (e d : ℝ × ℝ) :
      fderivWithin ℝ (fun q => fderivWithin ℝ f D q e) D p d =
        fderivWithin ℝ (fderivWithin ℝ f D) D p d e := by
    rw [fderivWithin_clm_apply (hD p hp) hd (differentiableWithinAt_const (c := e))]
    simp
  rw [iteratedFDerivWithin_two_apply f hD hp]
  have hv : ((-1 : ℝ),(1 : ℝ)) = ((0 : ℝ),(1 : ℝ)) - ((1 : ℝ),(0 : ℝ)) := by
    ext <;> norm_num
  change ((fderivWithin ℝ (fderivWithin ℝ f D) D p) (-1,1)) (-1,1) =
    fderivWithin ℝ (fun q => fderivWithin ℝ f D q (0,1)) D p (0,1) -
    fderivWithin ℝ (fun q => fderivWithin ℝ f D q (1,0)) D p (0,1) -
    (fderivWithin ℝ (fun q => fderivWithin ℝ f D q (0,1)) D p (1,0) -
    fderivWithin ℝ (fun q => fderivWithin ℝ f D q (1,0)) D p (1,0))
  rw [he, he, he, he]
  simp only [hv, map_sub, sub_apply]
  ring

end CriticalCollapse.GT14p2
