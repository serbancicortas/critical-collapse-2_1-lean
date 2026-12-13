module

public import CriticalCollapse.Proofs.LocexLean.Energy
public import CriticalCollapse.Proofs.Loc4b.AvgR
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Loc4 Loc4b

/-- The cutoff trapezoid T_{ε,s},, in (ρ,t) coordinates. -/
def cutoffTrapezoid (u v ε s : ℝ) : Set (ℝ × ℝ) :=
  {p | ε ≤ p.1 ∧ p.1 ≤ s ∧ u+p.1 ≤ p.2 ∧ p.2 ≤ v-p.1}

/-- Parametrization of the cutoff trapezoid by (ρ,x) with 0≤x≤1,
: t=u+ρ+(v-u-2ρ)x. -/
def trapezoidMap (u v : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, u+q.1+(v-u-2*q.1)*q.2)

/-- Graph node LOCEX-E: the rectangle parametrization
stays in the cutoff trapezoid, including the degenerate top face. -/
theorem locexE_trapezoidMap_mem {u v ε s : ℝ} (hs : s ≤ (v-u)/2)
    {q : ℝ × ℝ} (hq : q ∈ Icc (ε,0) (s,1)) :
    trapezoidMap u v q ∈ cutoffTrapezoid u v ε s := by
  rcases hq with ⟨⟨hε,hx⟩,hρ,hx1⟩
  have hw : 0 ≤ v-u-2*q.1 := by linarith
  refine ⟨hε,hρ,?_,?_⟩
  · change u+q.1 ≤ u+q.1+(v-u-2*q.1)*q.2
    nlinarith [mul_nonneg hw hx]
  · change u+q.1+(v-u-2*q.1)*q.2 ≤ v-q.1
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hx1)]

/-- Graph node LOCEX-E: the transformed radial flux
has the Jacobian factor v-u-2ρ. -/
theorem locexE_transformed_radial {D : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℝ}
    {u v : ℝ} {q : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D q)
    (hP : DifferentiableWithinAt ℝ P D q) :
    partialU D (fun p => (v-u-2*p.1)*P p) q =
      -2*P q + (v-u-2*q.1)*partialU D P q := by
  have hw : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => v-u-2*p.1) D q := by fun_prop
  rw [DoubleNull.partialU_mul hD hw hP]
  have he : partialU D (fun p : ℝ × ℝ => v-u-2*p.1) q = -2 := by
    unfold partialU
    have hh := ((hasFDerivWithinAt_fst (𝕜 := ℝ) (p := q) (s := D)).const_mul 2).const_sub (v-u)
    rw [hh.fderivWithin hD]
    simp
  rw [he]


/-- Graph node LOCEX-E: chain rule for the
trapezoid parametrization, with within-domain regularity only. -/
theorem locexE_trapezoid_chain {D K : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℝ}
    {u v : ℝ} (hm : MapsTo (trapezoidMap u v) D K)
    {q : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D q)
    (hP : DifferentiableWithinAt ℝ P K (trapezoidMap u v q)) :
    partialU D (fun p => P (trapezoidMap u v p)) q =
      partialU K P (trapezoidMap u v q) +
        (1-2*q.2)*partialV K P (trapezoidMap u v q) ∧
    partialV D (fun p => P (trapezoidMap u v p)) q =
      (v-u-2*q.1)*partialV K P (trapezoidMap u v q) := by
  have hf := hasFDerivWithinAt_fst (𝕜 := ℝ) (p := q) (s := D)
  have hs := hasFDerivWithinAt_snd (𝕜 := ℝ) (p := q) (s := D)
  have hmap := hf.prodMk ((hf.const_add u).add (((hf.const_mul 2).const_sub (v-u)).mul hs))
  have hc := hP.hasFDerivWithinAt.comp q hmap hm
  have he := hc.fderivWithin hD
  change fderivWithin ℝ (fun p => P (trapezoidMap u v p)) D q = _ at he
  constructor
  · unfold partialU
    rw [he]
    change fderivWithin ℝ P K (trapezoidMap u v q)
      (1, 1+((v-u-2*q.1)*0 + q.2 * -(2*1))) = _
    rw [CentreExt.clm_apply_pair]
    change 1 * partialU K P (trapezoidMap u v q) +
      (1+((v-u-2*q.1)*0 + q.2 * -(2*1))) * partialV K P (trapezoidMap u v q) = _
    simp only [partialU, partialV]
    ring
  · unfold partialV
    rw [he]
    change fderivWithin ℝ P K (trapezoidMap u v q)
      (0, 0+((v-u-2*q.1)*1 + q.2 * -(2*0))) = _
    rw [CentreExt.clm_apply_pair]
    change 0 * partialU K P (trapezoidMap u v q) +
      (0+((v-u-2*q.1)*1 + q.2 * -(2*0))) * partialV K P (trapezoidMap u v q) = _
    simp only [partialU, partialV]
    ring


/-- Piola radial flux for the cutoff rectangle,. -/
def trapezoidRadialFlux (u v : ℝ) (P : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (v-u-2*q.1)*P (trapezoidMap u v q)

/-- Piola temporal flux for the cutoff rectangle,. -/
def trapezoidTimeFlux (u v : ℝ) (P Q : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Q (trapezoidMap u v q) - (1-2*q.2)*P (trapezoidMap u v q)

/-- Graph node LOCEX-E: the divergence of the
transformed flux is the original divergence times the exact Jacobian v-u-2ρ. -/
theorem locexE_trapezoid_divergence {D K : Set (ℝ × ℝ)} {P Q : ℝ × ℝ → ℝ}
    {u v : ℝ} (hm : MapsTo (trapezoidMap u v) D K)
    {q : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D q)
    (hP : DifferentiableWithinAt ℝ P K (trapezoidMap u v q))
    (hQ : DifferentiableWithinAt ℝ Q K (trapezoidMap u v q)) :
    partialU D (trapezoidRadialFlux u v P) q +
      partialV D (trapezoidTimeFlux u v P Q) q =
      (v-u-2*q.1)*(partialU K P (trapezoidMap u v q) + partialV K Q (trapezoidMap u v q)) := by
  have hmap : DifferentiableWithinAt ℝ (trapezoidMap u v) D q := by
    unfold trapezoidMap; fun_prop
  have hpc : DifferentiableWithinAt ℝ (fun p => P (trapezoidMap u v p)) D q := hP.comp q hmap hm
  have hqc : DifferentiableWithinAt ℝ (fun p => Q (trapezoidMap u v p)) D q := hQ.comp q hmap hm
  have hw : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => 1-2*p.2) D q := by fun_prop
  have hwP : DifferentiableWithinAt ℝ (fun p => (1-2*p.2)*P (trapezoidMap u v p)) D q := hw.mul hpc
  have hwv : partialV D (fun p : ℝ × ℝ => 1-2*p.2) q = -2 := by
    unfold partialV
    have hh := ((hasFDerivWithinAt_snd (𝕜 := ℝ) (p := q) (s := D)).const_mul 2).const_sub 1
    rw [hh.fderivWithin hD]
    simp
  unfold trapezoidRadialFlux trapezoidTimeFlux
  rw [locexE_transformed_radial hD hpc,
    DoubleNull.partialV_sub hD hqc hwP, DoubleNull.partialV_mul hD hw hpc, hwv,
    (locexE_trapezoid_chain hm hD hP).1,
    (locexE_trapezoid_chain hm hD hP).2,
    (locexE_trapezoid_chain hm hD hQ).2]
  ring


/-- Graph node LOCEX-E: divergence theorem on the
parameter rectangle for C¹ fields within the closed rectangle, with no global C¹ premise. -/
theorem locexE_rectangle_divergence {ε s : ℝ} (hεs : ε < s)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc ε s ×ˢ Icc (0 : ℝ) 1))
    (hG : ContDiffOn ℝ 1 G (Icc ε s ×ˢ Icc (0 : ℝ) 1)) :
    (∫ ρ in ε..s, ∫ x in (0 : ℝ)..1,
      partialU (Icc ε s ×ˢ Icc (0 : ℝ) 1) F (ρ,x) +
        partialV (Icc ε s ×ˢ Icc (0 : ℝ) 1) G (ρ,x)) =
      ((∫ ρ in ε..s, G (ρ,1)) - ∫ ρ in ε..s, G (ρ,0)) +
      (∫ x in (0 : ℝ)..1, F (s,x)) - ∫ x in (0 : ℝ)..1, F (ε,x) := by
  let R := Icc ε s ×ˢ Icc (0 : ℝ) 1
  have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hεs).prod (uniqueDiffOn_Icc zero_lt_one)
  have hf' := hF.continuousOn_fderivWithin hR le_rfl
  have hg' := hG.continuousOn_fderivWithin hR le_rfl
  have hi : MeasureTheory.IntegrableOn
      (fun q => fderivWithin ℝ F R q (1,0) + fderivWithin ℝ G R q (0,1)) R :=
    ((hf'.clm_apply continuousOn_const).add (hg'.clm_apply continuousOn_const)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hdf : ∀ q ∈ Ioo ε s ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivAt F (fderivWithin ℝ F R q) q := by
    intro q hq
    have hqi : q ∈ interior R := by
      simpa only [R, interior_prod_eq, interior_Icc] using hq
    exact (hF.differentiableOn one_ne_zero _ (interior_subset hqi)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hqi)
  have hdg : ∀ q ∈ Ioo ε s ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivAt G (fderivWithin ℝ G R q) q := by
    intro q hq
    have hqi : q ∈ interior R := by
      simpa only [R, interior_prod_eq, interior_Icc] using hq
    exact (hG.differentiableOn one_ne_zero _ (interior_subset hqi)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hqi)
  have he := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt F G
    (fderivWithin ℝ F R) (fderivWithin ℝ G R) ε 0 s 1
    (by simpa only [uIcc_of_le hεs.le, uIcc_of_le zero_le_one] using hF.continuousOn)
    (by simpa only [uIcc_of_le hεs.le, uIcc_of_le zero_le_one] using hG.continuousOn)
    (by simpa only [min_eq_left hεs.le, max_eq_right hεs.le, min_eq_left zero_le_one,
      max_eq_right zero_le_one] using hdf)
    (by simpa only [min_eq_left hεs.le, max_eq_right hεs.le, min_eq_left zero_le_one,
      max_eq_right zero_le_one] using hdg)
    (by simpa only [uIcc_of_le hεs.le, uIcc_of_le zero_le_one] using hi)
  exact he


/-- Graph node LOCEX-E: integrated cutoff
trapezoid divergence identity in rectangle coordinates. The conormal boundary
fluxes have exactly the signs used in the scalar energy estimate. -/
theorem locexE_cutoff_divergence {K : Set (ℝ × ℝ)} {P Q : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε < s)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hP : ContDiffOn ℝ 1 P K) (hQ : ContDiffOn ℝ 1 Q K) :
    (∫ ρ in ε..s, ∫ x in (0 : ℝ)..1,
      (v-u-2*ρ)*(partialU K P (trapezoidMap u v (ρ,x)) +
        partialV K Q (trapezoidMap u v (ρ,x)))) =
      ((∫ ρ in ε..s, Q (ρ,v-ρ)+P (ρ,v-ρ)) - ∫ ρ in ε..s, Q (ρ,u+ρ)-P (ρ,u+ρ)) +
      (∫ x in (0 : ℝ)..1, trapezoidRadialFlux u v P (s,x)) -
      ∫ x in (0 : ℝ)..1, trapezoidRadialFlux u v P (ε,x) := by
  let R := Icc ε s ×ˢ Icc (0 : ℝ) 1
  have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hεs).prod (uniqueDiffOn_Icc zero_lt_one)
  have hmap : ContDiffOn ℝ 1 (trapezoidMap u v) R := by unfold trapezoidMap; fun_prop
  have hpc : ContDiffOn ℝ 1 (fun q => P (trapezoidMap u v q)) R := hP.comp hmap hm
  have hqc : ContDiffOn ℝ 1 (fun q => Q (trapezoidMap u v q)) R := hQ.comp hmap hm
  have hF : ContDiffOn ℝ 1 (trapezoidRadialFlux u v P) R := by
    unfold trapezoidRadialFlux
    exact (by fun_prop : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => v-u-2*q.1) R).mul hpc
  have hG : ContDiffOn ℝ 1 (trapezoidTimeFlux u v P Q) R := by
    unfold trapezoidTimeFlux
    exact hqc.sub ((by fun_prop : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => 1-2*q.2) R).mul hpc)
  have he := locexE_rectangle_divergence hεs hF hG
  have hl : (∫ ρ in ε..s, ∫ x in (0 : ℝ)..1,
      (v-u-2*ρ)*(partialU K P (trapezoidMap u v (ρ,x)) +
        partialV K Q (trapezoidMap u v (ρ,x)))) =
      ∫ ρ in ε..s, ∫ x in (0 : ℝ)..1,
        partialU R (trapezoidRadialFlux u v P) (ρ,x) +
        partialV R (trapezoidTimeFlux u v P Q) (ρ,x) := by
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hεs.le] at hρ
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hmem : (ρ,x) ∈ R := ⟨hρ,hx⟩
    exact (locexE_trapezoid_divergence (q := (ρ,x)) hm (hR _ hmem)
      (hP.differentiableOn one_ne_zero _ (hm hmem))
      (hQ.differentiableOn one_ne_zero _ (hm hmem))).symm
  rw [hl,he]
  have hm0 : ∀ ρ : ℝ, trapezoidMap u v (ρ,0) = (ρ,u+ρ) := by
    intro ρ; ext <;> simp [trapezoidMap]
  have hm1 : ∀ ρ : ℝ, trapezoidMap u v (ρ,1) = (ρ,v-ρ) := by
    intro ρ
    apply Prod.ext
    · rfl
    · change u+ρ+(v-u-2*ρ)*1 = v-ρ
      ring
  norm_num [trapezoidTimeFlux,hm0,hm1]


/-- Graph node LOCEX-E: exact affine change of
variables from a rectangle slice to its moving time interval, including zero width. -/
theorem locexE_slice_substitution (f : ℝ × ℝ → ℝ) (u v ρ : ℝ) :
    (∫ x in (0 : ℝ)..1, (v-u-2*ρ)*f (trapezoidMap u v (ρ,x))) =
      ∫ t in (u+ρ)..(v-ρ), f (ρ,t) := by
  have he := intervalIntegral.smul_integral_comp_mul_add
    (f := fun t => f (ρ,t)) (a := (0 : ℝ)) (b := 1) (v-u-2*ρ) (u+ρ)
  have hend : (v-u-2*ρ)+(u+ρ) = v-ρ := by ring
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,hend] at he
  calc
    _ = (v-u-2*ρ) * ∫ x in (0 : ℝ)..1, f (ρ,(v-u-2*ρ)*x+(u+ρ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      unfold trapezoidMap
      ring
    _ = _ := he

/-- Graph node LOCEX-E: the full cutoff trapezoid
flux identity with the original moving time intervals. Every C¹ assumption is
within the indicated domain K, and the two null fluxes are P-Q and P+Q. -/
theorem locexE_cutoff_flux {K : Set (ℝ × ℝ)} {P Q : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε < s)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hP : ContDiffOn ℝ 1 P K) (hQ : ContDiffOn ℝ 1 Q K) :
    (∫ t in (u+s)..(v-s), P (s,t)) +
      (∫ ρ in ε..s, P (ρ,u+ρ)-Q (ρ,u+ρ)) +
      (∫ ρ in ε..s, P (ρ,v-ρ)+Q (ρ,v-ρ)) =
      (∫ t in (u+ε)..(v-ε), P (ε,t)) +
      ∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ), partialU K P (ρ,t)+partialV K Q (ρ,t) := by
  have he := locexE_cutoff_divergence hεs hm hP hQ
  have hi : (∫ ρ in ε..s, ∫ x in (0 : ℝ)..1,
      (v-u-2*ρ)*(partialU K P (trapezoidMap u v (ρ,x)) +
        partialV K Q (trapezoidMap u v (ρ,x)))) =
      ∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ), partialU K P (ρ,t)+partialV K Q (ρ,t) := by
    apply intervalIntegral.integral_congr
    intro ρ _
    exact locexE_slice_substitution (fun q => partialU K P q+partialV K Q q) u v ρ
  have hsTop : (∫ x in (0 : ℝ)..1, trapezoidRadialFlux u v P (s,x)) =
      ∫ t in (u+s)..(v-s), P (s,t) := locexE_slice_substitution P u v s
  have hεTop : (∫ x in (0 : ℝ)..1, trapezoidRadialFlux u v P (ε,x)) =
      ∫ t in (u+ε)..(v-ε), P (ε,t) := locexE_slice_substitution P u v ε
  rw [hi,hsTop,hεTop] at he
  have hl : (∫ ρ in ε..s, Q (ρ,u+ρ)-P (ρ,u+ρ)) =
      -(∫ ρ in ε..s, P (ρ,u+ρ)-Q (ρ,u+ρ)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro ρ _
    ring
  rw [hl] at he
  have hr : (∫ ρ in ε..s, Q (ρ,v-ρ)+P (ρ,v-ρ)) =
      ∫ ρ in ε..s, P (ρ,v-ρ)+Q (ρ,v-ρ) := by
    apply intervalIntegral.integral_congr
    intro ρ _
    ring
  rw [hr] at he
  linarith

end CriticalCollapse.LocexLean
