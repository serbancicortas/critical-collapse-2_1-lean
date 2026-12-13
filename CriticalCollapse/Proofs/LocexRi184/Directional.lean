module

public import CriticalCollapse.Proofs.DoubleNull.GT02
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L119–129): a C³ field has C² time and radial
partials, using exactly the frozen within-domain coordinate derivatives. -/
theorem directional_regular {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) :
    ContDiffOn ℝ 2 (partialT D f) D ∧ ContDiffOn ℝ 2 (partialRho D f) D := by
  have hu := contDiffOn_partialU (n := 2) hf hD
  have hv := contDiffOn_partialV (n := 2) hf hD
  exact ⟨hu.add hv, hv.sub hu⟩

/-- Graph node RIA-JET (RI-GAPS-A L128–129): third radial and time derivatives,
and the two mixed derivatives, expanded in the eight ordered null derivatives.
The statement retains every order, so no commutation premise is required. -/
theorem directional_third {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialRho D (partialRho D (partialRho D f)) p =
      partialV D (partialV D (partialV D f)) p - partialV D (partialV D (partialU D f)) p -
      (partialV D (partialU D (partialV D f)) p - partialV D (partialU D (partialU D f)) p) -
      (partialU D (partialV D (partialV D f)) p - partialU D (partialV D (partialU D f)) p -
      (partialU D (partialU D (partialV D f)) p - partialU D (partialU D (partialU D f)) p)) ∧
    partialT D (partialT D (partialT D f)) p =
      partialU D (partialU D (partialU D f)) p + partialU D (partialU D (partialV D f)) p +
      (partialU D (partialV D (partialU D f)) p + partialU D (partialV D (partialV D f)) p) +
      (partialV D (partialU D (partialU D f)) p + partialV D (partialU D (partialV D f)) p +
      (partialV D (partialV D (partialU D f)) p + partialV D (partialV D (partialV D f)) p)) ∧
    partialT D (partialT D (partialRho D f)) p =
      partialU D (partialU D (partialV D f)) p - partialU D (partialU D (partialU D f)) p +
      (partialU D (partialV D (partialV D f)) p - partialU D (partialV D (partialU D f)) p) +
      (partialV D (partialU D (partialV D f)) p - partialV D (partialU D (partialU D f)) p +
      (partialV D (partialV D (partialV D f)) p - partialV D (partialV D (partialU D f)) p)) ∧
    partialT D (partialRho D (partialRho D f)) p =
      partialU D (partialV D (partialV D f)) p - partialU D (partialV D (partialU D f)) p -
      (partialU D (partialU D (partialV D f)) p - partialU D (partialU D (partialU D f)) p) +
      (partialV D (partialV D (partialV D f)) p - partialV D (partialV D (partialU D f)) p -
      (partialV D (partialU D (partialV D f)) p - partialV D (partialU D (partialU D f)) p)) := by
  have hU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hV : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
  have hUU := differentiableWithinAt_partialU hU hD hp
  have hUV := differentiableWithinAt_partialU hV hD hp
  have hVU := differentiableWithinAt_partialV hU hD hp
  have hVV := differentiableWithinAt_partialV hV hD hp
  have hu := differentiableWithinAt_of_contDiffOn hU (by norm_num) hp
  have hv := differentiableWithinAt_of_contDiffOn hV (by norm_num) hp
  have hsum : EqOn (partialT D (partialT D f))
      (fun q => partialU D (partialU D f) q + partialU D (partialV D f) q +
        (partialV D (partialU D f) q + partialV D (partialV D f) q)) D := by
    intro q hq
    have hqu := differentiableWithinAt_of_contDiffOn hU (by norm_num) hq
    have hqv := differentiableWithinAt_of_contDiffOn hV (by norm_num) hq
    rw [partialT, partialT_def, partialU_add (hD q hq) hqu hqv,
      partialV_add (hD q hq) hqu hqv]
  have hdiff : EqOn (partialRho D (partialRho D f))
      (fun q => partialV D (partialV D f) q - partialV D (partialU D f) q -
        (partialU D (partialV D f) q - partialU D (partialU D f) q)) D := by
    intro q hq
    have hqu := differentiableWithinAt_of_contDiffOn hU (by norm_num) hq
    have hqv := differentiableWithinAt_of_contDiffOn hV (by norm_num) hq
    rw [partialRho, partialRho_def, partialU_sub (hD q hq) hqv hqu,
      partialV_sub (hD q hq) hqv hqu]
  have hmix : EqOn (partialT D (partialRho D f))
      (fun q => partialU D (partialV D f) q - partialU D (partialU D f) q +
        (partialV D (partialV D f) q - partialV D (partialU D f) q)) D := by
    intro q hq
    have hqu := differentiableWithinAt_of_contDiffOn hU (by norm_num) hq
    have hqv := differentiableWithinAt_of_contDiffOn hV (by norm_num) hq
    rw [partialT, partialRho_def, partialU_sub (hD q hq) hqv hqu,
      partialV_sub (hD q hq) hqv hqu]
  have hrrU := partialU_congr hdiff hp
  have hrrV := partialV_congr hdiff hp
  have httU := partialU_congr hsum hp
  have httV := partialV_congr hsum hp
  have htrU := partialU_congr hmix hp
  have htrV := partialV_congr hmix hp
  have hrrr : partialRho D (partialRho D (partialRho D f)) p =
      partialV D (partialRho D (partialRho D f)) p - partialU D (partialRho D (partialRho D f)) p := rfl
  have httt : partialT D (partialT D (partialT D f)) p =
      partialU D (partialT D (partialT D f)) p + partialV D (partialT D (partialT D f)) p := rfl
  have httr : partialT D (partialT D (partialRho D f)) p =
      partialU D (partialT D (partialRho D f)) p + partialV D (partialT D (partialRho D f)) p := rfl
  have htrr : partialT D (partialRho D (partialRho D f)) p =
      partialU D (partialRho D (partialRho D f)) p + partialV D (partialRho D (partialRho D f)) p := rfl
  rw [hrrr, httt, httr, htrr, hrrU, hrrV, httU, httV, htrU, htrV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialV_sub (hD p hp) (hVV.fun_sub hVU) (hUV.fun_sub hUU),
      partialU_sub (hD p hp) (hVV.fun_sub hVU) (hUV.fun_sub hUU),
      partialV_sub (hD p hp) hVV hVU, partialU_sub (hD p hp) hVV hVU,
      partialV_sub (hD p hp) hUV hUU, partialU_sub (hD p hp) hUV hUU]
  · rw [partialU_add (hD p hp) (hUU.fun_add hUV) (hVU.fun_add hVV),
      partialV_add (hD p hp) (hUU.fun_add hUV) (hVU.fun_add hVV),
      partialU_add (hD p hp) hUU hUV, partialV_add (hD p hp) hUU hUV,
      partialU_add (hD p hp) hVU hVV, partialV_add (hD p hp) hVU hVV]
  · rw [partialU_add (hD p hp) (hUV.fun_sub hUU) (hVV.fun_sub hVU),
      partialV_add (hD p hp) (hUV.fun_sub hUU) (hVV.fun_sub hVU),
      partialU_sub (hD p hp) hUV hUU, partialV_sub (hD p hp) hUV hUU,
      partialU_sub (hD p hp) hVV hVU, partialV_sub (hD p hp) hVV hVU]
  · rw [partialU_sub (hD p hp) (hVV.fun_sub hVU) (hUV.fun_sub hUU),
      partialV_sub (hD p hp) (hVV.fun_sub hVU) (hUV.fun_sub hUU),
      partialU_sub (hD p hp) hVV hVU, partialV_sub (hD p hp) hVV hVU,
      partialU_sub (hD p hp) hUV hUU, partialV_sub (hD p hp) hUV hUU]

/-- Graph node RIA-JET (RI-GAPS-A L128–129): all mixed third null derivatives
commute at the boundary. Interior commutation is passed to the boundary using C³
within the domain, without any regularity assumption outside it. -/
theorem third_commutations {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ}
    (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialV D (partialU D (partialV D f)) p = partialU D (partialV D (partialV D f)) p ∧
    partialU D (partialV D (partialU D f)) p = partialU D (partialU D (partialV D f)) p ∧
    partialV D (partialV D (partialU D f)) p = partialU D (partialV D (partialV D f)) p ∧
    partialV D (partialU D (partialU D f)) p = partialU D (partialU D (partialV D f)) p := by
  have hU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hV : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
  have hUV : ContDiffOn ℝ 1 (partialU D (partialV D f)) D :=
    contDiffOn_partialU (n := 1) hV hD
  have hVU : ContDiffOn ℝ 1 (partialV D (partialU D f)) D :=
    contDiffOn_partialV (n := 1) hU hD
  have he : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) (interior D) := by
    intro q hq
    exact (partialU_partialV_comm (hf.of_le (by norm_num)) hD (interior_subset hq)
      (subset_closure hq)).symm
  have hdu := GT03.partialU_eq_of_eqOn_interior hD hVU hUV he hp hpi
  have hdz := GT03.fderivWithin_eq_zero_of_eqOn_interior hD (hVU.sub hUV)
    (fun q hq => sub_eq_zero.mpr (he hq)) hp hpi
  have hdv : partialV D (partialV D (partialU D f)) p =
      partialV D (partialU D (partialV D f)) p := by
    have hh := partialV_sub (hD p hp) (hVU.differentiableOn one_ne_zero p hp)
      (hUV.differentiableOn one_ne_zero p hp)
    have hz : partialV D (fun q => partialV D (partialU D f) q -
        partialU D (partialV D f) q) p = 0 := by
      change fderivWithin ℝ (fun q => partialV D (partialU D f) q -
        partialU D (partialV D f) q) D p (0,1) = 0
      rw [hdz]
      rfl
    linarith
  have hcv := (partialU_partialV_comm hV hD hp hpi).symm
  have hcu := (partialU_partialV_comm hU hD hp hpi).symm
  exact ⟨hcv, hdu, hdv.trans hcv, hcu.trans hdu⟩

end CriticalCollapse.LocexRi184
