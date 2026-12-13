module

public import Mathlib
public import CriticalCollapse.Proofs.Ext.Gronwall
public import CriticalCollapse.Proofs.Ode.MgW3vNC1

@[expose] public section

/-!
# Difference quotient route for MG-W3V

The estimates in this file formalize the Grönwall step in
 L1081–L1096. The basic quotient estimates are rechecked from; the limit equation
below is imposed on the full closed box, correcting the audited endpoint gap.
-/

namespace CriticalCollapse
namespace W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- The Volterra carrier from on the box
`[0,u₁] × [v₀,v₂]`. The fields are exactly (V), `z₀ ∈ C¹`, `a ∈ C²`,
`S ∈ C¹`, and `Z ∈ C⁰` used by the difference quotient route. -/
structure VolterraBox (u₁ v₀ v₂ : ℝ) where
  u₁_positive : 0 < u₁
  v_bounds : v₀ < v₂
  z0 : ℝ → ℝ
  a : ℝ × ℝ → ℝ
  S : ℝ × ℝ → ℝ
  Z : ℝ × ℝ → ℝ
  z0_reg : ContDiffOn ℝ 1 z0 (Icc v₀ v₂)
  a_reg : ContDiffOn ℝ 2 a (Icc 0 u₁ ×ˢ Icc v₀ v₂)
  S_reg : ContDiffOn ℝ 1 S (Icc 0 u₁ ×ˢ Icc v₀ v₂)
  Z_cont : ContinuousOn Z (Icc 0 u₁ ×ˢ Icc v₀ v₂)
  volterra : ∀ u ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂,
    Z (u, v) = z0 v + ∫ s in 0..u, (a (s, v) * Z (s, v) + S (s, v))

/-- The difference quotient `D_h f(u,v)` in. -/
noncomputable def differenceQuotient (f : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  (f (p.1, p.2 + h) - f p) / h

/-- The one-variable difference quotient `D_h z₀(v)` from. -/
noncomputable def scalarDifferenceQuotient (f : ℝ → ℝ) (h v : ℝ) : ℝ :=
  (f (v + h) - f v) / h

/-- Heine–Cantor modulus for a jointly continuous parameter derivative on a
compact rectangle, as used for `z₀'`, `∂ᵥa`, and `∂ᵥS` in. -/
theorem compactContinuousOn_has_uniform_modulus
    {P V : Set ℝ} {d : ℝ × ℝ → ℝ}
    (hP : IsCompact P) (hV : IsCompact V)
    (hd : ContinuousOn d (P ×ˢ V)) :
    ∀ ε > 0, ∃ δ > 0, ∀ p ∈ P, ∀ x ∈ V, ∀ y ∈ V,
      |x - y| < δ → |d (p, x) - d (p, y)| < ε := by
  have huc : UniformContinuousOn d (P ×ˢ V) :=
    (hP.prod hV).uniformContinuousOn_of_continuous hd
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp x hx y hy hxy
  have hdist : dist (p, x) (p, y) < δ := by simpa [Real.dist_eq] using hxy
  have h := hmod (p, x) ⟨hp, hx⟩ (p, y) ⟨hp, hy⟩ hdist
  simpa [Real.dist_eq] using h

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095), uniform one-variable quotient
estimate: a uniformly continuous derivative controls all difference quotients
on an interior parameter set. -/
theorem scalarDifferenceQuotient_uniform
    {P : Set ℝ} {lo hi : ℝ} {f d : ℝ → ℝ → ℝ}
    (hcont : ∀ p ∈ P, ContinuousOn (f p) (Icc lo hi))
    (hderiv : ∀ p ∈ P, ∀ x ∈ Ioo lo hi, HasDerivAt (f p) (d p x) x)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ p ∈ P, ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
      |x - y| < δ → |d p x - d p y| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ p ∈ P, ∀ v ∈ Icc lo hi, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc lo hi →
        |scalarDifferenceQuotient (f p) h v - d p v| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδmod⟩ := hmod ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp v hv h hh hsmall hvh
  by_cases hpos : 0 < h
  · have hab : v < v + h := by linarith
    have hseg : Icc v (v + h) ⊆ Icc lo hi := by
      intro x hx
      exact ⟨le_trans hv.1 hx.1, le_trans hx.2 hvh.2⟩
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (f := f p) (f' := d p) hab ((hcont p hp).mono hseg)
      (fun x hx => hderiv p hp x (by exact ⟨lt_of_le_of_lt hv.1 hx.1,
        lt_of_lt_of_le hx.2 hvh.2⟩))
    have hsmall' : h < δ := by simpa [abs_of_pos hpos] using hsmall
    have hcv : |c - v| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hc.1, hc.2, hsmall']
    have hcI : c ∈ Icc lo hi := hseg (Ioo_subset_Icc_self hc)
    have hquot : scalarDifferenceQuotient (f p) h v = d p c := by
      simp only [scalarDifferenceQuotient]
      rw [hcs]
      field_simp [ne_of_gt hpos]
      ring
    rw [hquot]
    exact hδmod p hp c hcI v hv hcv
  · have hneg : h < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hh
    have hab : v + h < v := by linarith
    have hseg : Icc (v + h) v ⊆ Icc lo hi := by
      intro x hx
      exact ⟨le_trans hvh.1 hx.1, le_trans hx.2 hv.2⟩
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (f := f p) (f' := d p) hab ((hcont p hp).mono hseg)
      (fun x hx => hderiv p hp x (by exact ⟨lt_of_le_of_lt hvh.1 hx.1,
        lt_of_lt_of_le hx.2 hv.2⟩))
    have hsmall' : -h < δ := by simpa [abs_of_neg hneg] using hsmall
    have hcv : |c - v| < δ := by
      rw [abs_of_neg (sub_neg.mpr hc.2)]
      linarith [hc.1, hc.2, hsmall', hneg]
    have hcI : c ∈ Icc lo hi := hseg (Ioo_subset_Icc_self hc)
    have hquot : scalarDifferenceQuotient (f p) h v = d p c := by
      simp only [scalarDifferenceQuotient]
      rw [hcs]
      field_simp [ne_of_lt hneg]
      ring
    rw [hquot]
    exact hδmod p hp c hcI v hv hcv

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): joint continuity of a derivative
on a compact parameter rectangle gives uniform convergence of the corresponding
parameter difference quotients on its interior. -/
theorem scalarDifferenceQuotient_uniform_of_compact
    {P : Set ℝ} {lo hi : ℝ} {f : ℝ → ℝ → ℝ} {d : ℝ × ℝ → ℝ}
    (hP : IsCompact P) (hd : ContinuousOn d (P ×ˢ Icc lo hi))
    (hcont : ∀ p ∈ P, ContinuousOn (f p) (Icc lo hi))
    (hderiv : ∀ p ∈ P, ∀ x ∈ Ioo lo hi, HasDerivAt (f p) (d (p, x)) x) :
    ∀ ε > 0, ∃ δ > 0, ∀ p ∈ P, ∀ v ∈ Icc lo hi, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc lo hi →
        |scalarDifferenceQuotient (f p) h v - d (p, v)| < ε := by
  apply scalarDifferenceQuotient_uniform hcont hderiv
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ :=
    compactContinuousOn_has_uniform_modulus hP isCompact_Icc hd ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp x hx y hy hxy
  exact hmod p hp x hx y hy hxy

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): the C¹ Volterra datum `z₀`
has uniformly convergent difference quotients on the inner parameter interval. -/
theorem volterraDatum_differenceQuotient_uniform
    {u₁ v₀ v₂ : ℝ} (B : VolterraBox u₁ v₀ v₂) :
    ∀ ε > 0, ∃ δ > 0, ∀ v ∈ Icc v₀ v₂, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc v₀ v₂ →
        |scalarDifferenceQuotient B.z0 h v - derivWithin B.z0 (Icc v₀ v₂) v| < ε := by
  let P : Set ℝ := {0}
  let d : ℝ × ℝ → ℝ := fun q => derivWithin B.z0 (Icc v₀ v₂) q.2
  have hP : IsCompact P := isCompact_singleton
  have hd0 : ContinuousOn (derivWithin B.z0 (Icc v₀ v₂)) (Icc v₀ v₂) :=
    B.z0_reg.continuousOn_derivWithin (uniqueDiffOn_Icc B.v_bounds) le_rfl
  have hd : ContinuousOn d (P ×ˢ Icc v₀ v₂) := by
    apply hd0.comp continuousOn_snd
    intro q hq
    exact hq.2
  have hcont : ∀ p ∈ P, ContinuousOn (fun x : ℝ => B.z0 x) (Icc v₀ v₂) := by
    intro p hp
    exact B.z0_reg.continuousOn
  have hderiv : ∀ p ∈ P, ∀ x ∈ Ioo v₀ v₂,
      HasDerivAt (fun y => B.z0 y) (d (p, x)) x := by
    intro p hp x hx
    have hnh : Icc v₀ v₂ ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hAt : ContDiffAt ℝ 1 B.z0 x := B.z0_reg.contDiffAt hnh
    have hD : HasDerivAt B.z0 (deriv B.z0 x) x :=
      (hAt.differentiableAt (by norm_num)).hasDerivAt
    change HasDerivAt B.z0 (derivWithin B.z0 (Icc v₀ v₂) x) x
    rw [derivWithin_of_mem_nhds hnh]
    exact hD
  simpa [P, d] using
    (scalarDifferenceQuotient_uniform_of_compact hP hd hcont hderiv)

/-- MG-W3V#dv3phi/route-difference-quotients
( L1087–L1095): a within-domain `C¹` function
has the expected derivative along each vertical parameter slice at interior
parameter values. -/
theorem hasDerivAt_parameterSlice_of_contDiffOn
    {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {lo hi p v : ℝ}
    (hf : ContDiffOn ℝ 1 f K) (hv : v ∈ Ioo lo hi)
    (hp : (p, v) ∈ K)
    (hpath : Set.MapsTo (fun q : ℝ => (p, q)) (Icc lo hi) K) :
    HasDerivAt (fun q => f (p, q))
      (fderivWithin ℝ f K (p, v) (0, 1)) v := by
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f K (p, v)) K (p, v) :=
    (hf.differentiableOn (by norm_num) (p, v) hp).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun q : ℝ => (p, q)) (0, 1) (Icc lo hi) v := by
    have hAt : HasDerivAt (fun q : ℝ => (p, q)) (0, 1) v :=
      (hasDerivAt_const v p).prodMk (hasDerivAt_id v)
    exact hAt.hasDerivWithinAt
  have hcomp := hfd.comp_hasDerivWithinAt v hline hpath
  have hnh : Icc lo hi ∈ 𝓝 v := Icc_mem_nhds hv.1 hv.2
  have hAt := hcomp.hasDerivAt hnh
  simpa [Function.comp_def] using hAt

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): on a nondegenerate closed
rectangle, a `C¹` function's vertical difference quotients converge uniformly
to its within-domain vertical partial derivative on the interior. -/
theorem contDiffOn_box_parameterDifferenceQuotient_uniform
    {u₁ v₀ v₂ : ℝ} (hu₁ : 0 < u₁) (hv₀ : v₀ < v₂)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 u₁ ×ˢ Icc v₀ v₂)) :
    ∀ ε > 0, ∃ δ > 0, ∀ p ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc v₀ v₂ →
        |scalarDifferenceQuotient (fun q => f (p, q)) h v -
          partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) f (p, v)| < ε := by
  let K : Set (ℝ × ℝ) := Icc 0 u₁ ×ˢ Icc v₀ v₂
  have hK : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc hu₁).prod (uniqueDiffOn_Icc hv₀)
  have hV : ContDiffOn ℝ 0 (partialV K f) K := by
    exact DoubleNull.contDiffOn_partialV (n := 0) hf hK
  have hd : ContinuousOn (fun q : ℝ × ℝ => partialV K f q) K :=
    hV.continuousOn
  have hcont : ∀ p ∈ Icc 0 u₁, ContinuousOn (fun q => f (p, q)) (Icc v₀ v₂) := by
    intro p hp
    have hpath : ContinuousOn (fun q : ℝ => (p, q)) (Icc v₀ v₂) :=
      continuousOn_const.prodMk continuousOn_id
    have hmap : Set.MapsTo (fun q : ℝ => (p, q)) (Icc v₀ v₂) K := by
      intro q hq
      exact ⟨hp, hq⟩
    exact hf.continuousOn.comp hpath hmap
  have hderiv : ∀ p ∈ Icc 0 u₁, ∀ q ∈ Ioo v₀ v₂,
      HasDerivAt (fun x => f (p, x)) (partialV K f (p, q)) q := by
    intro p hp q hq
    apply hasDerivAt_parameterSlice_of_contDiffOn hf hq
    · exact ⟨hp, Ioo_subset_Icc_self hq⟩
    · intro x hx
      exact ⟨hp, hx⟩
  simpa [K, partialV] using
    (scalarDifferenceQuotient_uniform_of_compact isCompact_Icc hd hcont hderiv)

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): the `C²` coefficient `a` has
uniformly convergent vertical difference quotients on the inner box. -/
theorem volterraCoefficientA_differenceQuotient_uniform
    {u₁ v₀ v₂ : ℝ} (B : VolterraBox u₁ v₀ v₂) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc v₀ v₂ →
        |scalarDifferenceQuotient (fun q => B.a (s, q)) h v -
          partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.a (s, v)| < ε := by
  exact contDiffOn_box_parameterDifferenceQuotient_uniform B.u₁_positive B.v_bounds
    (B.a_reg.of_le (by norm_num))

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): the `C¹` source term `S` has
uniformly convergent vertical difference quotients on the inner box. -/
theorem volterraSourceS_differenceQuotient_uniform
    {u₁ v₀ v₂ : ℝ} (B : VolterraBox u₁ v₀ v₂) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂, ∀ h,
      h ≠ 0 → |h| < δ → v + h ∈ Icc v₀ v₂ →
        |scalarDifferenceQuotient (fun q => B.S (s, q)) h v -
          partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.S (s, v)| < ε := by
  exact contDiffOn_box_parameterDifferenceQuotient_uniform B.u₁_positive B.v_bounds B.S_reg

/-- The source's pointwise summand whose supremum defines `εₕ` in
. -/
noncomputable def volterraErrorMajorant {u₁ v₀ v₂ : ℝ}
    (B : VolterraBox u₁ v₀ v₂) (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  |scalarDifferenceQuotient B.z0 h p.2 - derivWithin B.z0 (Icc v₀ v₂) p.2| +
    u₁ * (|B.a (p.1, p.2 + h) - B.a p| * |W p| +
      |scalarDifferenceQuotient (fun q => B.a (p.1, q)) h p.2 -
        partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.a p| * |B.Z p| +
      |scalarDifferenceQuotient (fun q => B.S (p.1, q)) h p.2 -
        partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.S p|)

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1095): if the candidate `W` is
continuous, the source's error majorant tends uniformly to zero on the interior
parameter box. -/
theorem volterraErrorMajorant_tendsto_zero
    {u₁ v₀ v₂ : ℝ} (B : VolterraBox u₁ v₀ v₂) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (Icc 0 u₁ ×ˢ Icc v₀ v₂)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ →
      ∀ s ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂, v + h ∈ Icc v₀ v₂ →
        volterraErrorMajorant B W h (s, v) < ε := by
  let K : Set (ℝ × ℝ) := Icc 0 u₁ ×ˢ Icc v₀ v₂
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MW, hMW⟩ := hKc.exists_bound_of_continuousOn hW
  obtain ⟨MZ, hMZ⟩ := hKc.exists_bound_of_continuousOn B.Z_cont
  let CW : ℝ := max MW 0
  let CZ : ℝ := max MZ 0
  have hCW : 0 ≤ CW := le_max_right _ _
  have hCZ : 0 ≤ CZ := le_max_right _ _
  intro ε hε
  let η : ℝ := ε / (4 * (1 + u₁ * (CW + CZ + 1)))
  have hη : 0 < η := by
    have hden : 0 < 4 * (1 + u₁ * (CW + CZ + 1)) := by
      have hu : 0 < u₁ := B.u₁_positive
      positivity
    dsimp [η]
    exact div_pos hε hden
  obtain ⟨δz, hδz, hz⟩ := volterraDatum_differenceQuotient_uniform B η hη
  obtain ⟨δa, hδa, ha⟩ := volterraCoefficientA_differenceQuotient_uniform B η hη
  obtain ⟨δs, hδs, hs⟩ := volterraSourceS_differenceQuotient_uniform B η hη
  obtain ⟨δsh, hδsh, hsh⟩ := compactContinuousOn_has_uniform_modulus
    isCompact_Icc isCompact_Icc B.a_reg.continuousOn η hη
  let δ := min δz (min δsh (min δa δs))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_z : δ ≤ δz := by dsimp [δ]; exact min_le_left _ _
  have hδ_sh : δ ≤ δsh := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ_a : δ ≤ δa := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_s : δ ≤ δs := by
    dsimp [δ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, ?_⟩
  intro h hh hsmall s hsu v hv hvh
  have hsmall_z : |h| < δz := lt_of_lt_of_le hsmall hδ_z
  have hsmall_sh : |h| < δsh := lt_of_lt_of_le hsmall hδ_sh
  have hsmall_a : |h| < δa := lt_of_lt_of_le hsmall hδ_a
  have hsmall_s : |h| < δs := lt_of_lt_of_le hsmall hδ_s
  have hvcc : v ∈ Icc v₀ v₂ := hv
  have hpK : (s, v) ∈ K := ⟨hsu, hvcc⟩
  have hWnorm : |W (s, v)| ≤ CW := by
    rw [← Real.norm_eq_abs]
    exact le_trans (hMW (s, v) hpK) (le_max_left _ _)
  have hZnorm : |B.Z (s, v)| ≤ CZ := by
    rw [← Real.norm_eq_abs]
    exact le_trans (hMZ (s, v) hpK) (le_max_left _ _)
  have hzterm :
      |scalarDifferenceQuotient B.z0 h v - derivWithin B.z0 (Icc v₀ v₂) v| < η :=
    hz v hvcc h hh hsmall_z hvh
  have hshterm : |B.a (s, v + h) - B.a (s, v)| < η := by
    have hhxy : |(v + h) - v| < δsh := by simpa using hsmall_sh
    exact hsh s hsu (v + h) hvh v hvcc hhxy
  have haterm :
      |scalarDifferenceQuotient (fun q => B.a (s, q)) h v -
        partialV K B.a (s, v)| < η := ha s hsu v hvcc h hh hsmall_a hvh
  have hsterm :
      |scalarDifferenceQuotient (fun q => B.S (s, q)) h v -
        partialV K B.S (s, v)| < η := hs s hsu v hvcc h hh hsmall_s hvh
  have hprodW : |B.a (s, v + h) - B.a (s, v)| * |W (s, v)| ≤ η * CW :=
    (mul_le_mul_of_nonneg_right (le_of_lt hshterm) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hWnorm (le_of_lt hη))
  have hprodZ :
      |scalarDifferenceQuotient (fun q => B.a (s, q)) h v - partialV K B.a (s, v)| *
        |B.Z (s, v)| ≤ η * CZ :=
    (mul_le_mul_of_nonneg_right (le_of_lt haterm) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hZnorm (le_of_lt hη))
  have hprod :
      |B.a (s, v + h) - B.a (s, v)| * |W (s, v)| +
        |scalarDifferenceQuotient (fun q => B.a (s, q)) h v -
          partialV K B.a (s, v)| * |B.Z (s, v)| ≤ η * CW + η * CZ :=
    add_le_add hprodW hprodZ
  have htotal : volterraErrorMajorant B W h (s, v) ≤
      η + u₁ * (η * CW + η * CZ + η) := by
    unfold volterraErrorMajorant
    apply add_le_add (le_of_lt hzterm)
    apply mul_le_mul_of_nonneg_left _ B.u₁_positive.le
    linarith [hprod, le_of_lt hsterm]
  have hηeq : η * (4 * (1 + u₁ * (CW + CZ + 1))) = ε := by
    dsimp [η]
    have hu : 0 < u₁ := B.u₁_positive
    have hD : 0 < 1 + u₁ * (CW + CZ + 1) := by positivity
    have hden : 4 * (1 + u₁ * (CW + CZ + 1)) ≠ 0 :=
      ne_of_gt (by positivity)
    field_simp [hden]
  have hfin : η + u₁ * (η * CW + η * CZ + η) < ε := by nlinarith [hηeq]
  exact htotal.trans_lt hfin

/-- The difference quotient error `E_h = D_h Z - W` in. -/
noncomputable def differenceQuotientError (Z W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  differenceQuotient Z h p - W p

/-- The candidate equation for `W` on the full closed parameter interval, with derivatives
taken within that interval. -/
def satisfiesDifferenceQuotientLimitEquation (B : VolterraBox u₁ v₀ v₂)
    (W : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn W (Icc 0 u₁ ×ˢ Icc v₀ v₂) ∧
  ∀ u ∈ Icc 0 u₁, ∀ v ∈ Icc v₀ v₂,
    W (u, v) = derivWithin B.z0 (Icc v₀ v₂) v + ∫ s in 0..u,
      (B.a (s, v) * W (s, v) +
        partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.a (s, v) * B.Z (s, v) +
        partialV (Icc 0 u₁ ×ˢ Icc v₀ v₂) B.S (s, v))

/-- MG-W3V#dv3phi/route-difference-quotients
( L1081–L1084): the difference quotient of (V)
satisfies the source's linear Volterra identity whenever both parameter values
remain in the box. -/
theorem differenceQuotient_volterra_identity
    {u₁ v₀ v₂ : ℝ} (B : VolterraBox u₁ v₀ v₂)
    {u h vParam : ℝ}
    (hu : u ∈ Icc 0 u₁) (hv : vParam ∈ Icc v₀ v₂)
    (hvh : vParam + h ∈ Icc v₀ v₂) (hh : h ≠ 0) :
    differenceQuotient B.Z h (u, vParam) =
      scalarDifferenceQuotient B.z0 h vParam +
        ∫ s in 0..u,
          (B.a (s, vParam + h) * differenceQuotient B.Z h (s, vParam) +
            differenceQuotient B.a h (s, vParam) * B.Z (s, vParam) +
            differenceQuotient B.S h (s, vParam)) := by
  let J := Icc 0 u
  let F₁ : ℝ → ℝ := fun s => B.a (s, vParam + h) * B.Z (s, vParam + h) + B.S (s, vParam + h)
  let F₀ : ℝ → ℝ := fun s => B.a (s, vParam) * B.Z (s, vParam) + B.S (s, vParam)
  have hu₀ : 0 ≤ u := hu.1
  have hpath₁ : ContinuousOn (fun s : ℝ => (s, vParam + h)) J :=
    continuousOn_id.prodMk continuousOn_const
  have hpath₀ : ContinuousOn (fun s : ℝ => (s, vParam)) J :=
    continuousOn_id.prodMk continuousOn_const
  have hmap₁ : Set.MapsTo (fun s : ℝ => (s, vParam + h)) J
      (Icc 0 u₁ ×ˢ Icc v₀ v₂) := by
    intro s hs
    exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hvh⟩
  have hmap₀ : Set.MapsTo (fun s : ℝ => (s, vParam)) J
      (Icc 0 u₁ ×ˢ Icc v₀ v₂) := by
    intro s hs
    exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hv⟩
  have hF₁ : ContinuousOn F₁ J := by
    dsimp [F₁]
    exact ((B.a_reg.continuousOn.comp hpath₁ hmap₁).mul
      (B.Z_cont.comp hpath₁ hmap₁)).add (B.S_reg.continuousOn.comp hpath₁ hmap₁)
  have hF₀ : ContinuousOn F₀ J := by
    dsimp [F₀]
    exact ((B.a_reg.continuousOn.comp hpath₀ hmap₀).mul
      (B.Z_cont.comp hpath₀ hmap₀)).add (B.S_reg.continuousOn.comp hpath₀ hmap₀)
  have hF₁i : IntervalIntegrable F₁ volume 0 u := hF₁.intervalIntegrable_of_Icc hu₀
  have hF₀i : IntervalIntegrable F₀ volume 0 u := hF₀.intervalIntegrable_of_Icc hu₀
  have hV₁ := B.volterra u hu (vParam + h) hvh
  have hV₀ := B.volterra u hu vParam hv
  have hVdiff : B.Z (u, vParam + h) - B.Z (u, vParam) =
      (B.z0 (vParam + h) + ∫ s in 0..u, F₁ s) -
        (B.z0 vParam + ∫ s in 0..u, F₀ s) := by
    rw [hV₁, hV₀]
  have hId : ∀ s ∈ uIcc 0 u,
      (F₁ s - F₀ s) / h =
        (B.a (s, vParam + h) * differenceQuotient B.Z h (s, vParam) +
          differenceQuotient B.a h (s, vParam) * B.Z (s, vParam) +
          differenceQuotient B.S h (s, vParam)) := by
    intro s hs
    simp only [F₁, F₀, differenceQuotient]
    field_simp [hh]
    ring
  have hsplit :
      ((B.z0 (vParam + h) + ∫ s in 0..u, F₁ s) -
        (B.z0 vParam + ∫ s in 0..u, F₀ s)) / h =
        scalarDifferenceQuotient B.z0 h vParam +
          (∫ s in 0..u, F₁ s - F₀ s) / h := by
    rw [intervalIntegral.integral_sub hF₁i hF₀i]
    simp only [scalarDifferenceQuotient]
    ring
  calc
    differenceQuotient B.Z h (u, vParam) =
        ((B.z0 (vParam + h) + ∫ s in 0..u, F₁ s) -
          (B.z0 vParam + ∫ s in 0..u, F₀ s)) / h := by
      simp only [differenceQuotient]
      rw [hVdiff]
    _ = scalarDifferenceQuotient B.z0 h vParam +
        (∫ s in 0..u, F₁ s - F₀ s) / h := hsplit
    _ = scalarDifferenceQuotient B.z0 h vParam +
        ∫ s in 0..u, (F₁ s - F₀ s) / h := by
      rw [← intervalIntegral.integral_div]
    _ = scalarDifferenceQuotient B.z0 h vParam +
        ∫ s in 0..u,
          (B.a (s, vParam + h) * differenceQuotient B.Z h (s, vParam) +
            differenceQuotient B.a h (s, vParam) * B.Z (s, vParam) +
            differenceQuotient B.S h (s, vParam)) := by
      congr 1
      refine intervalIntegral.integral_congr ?_
      exact hId

/-- MG-W3V#dv3phi/route-difference-quotients
( L1081–L1092): for fixed nonzero `h`, the
difference quotient error is continuous on an inner set whenever both its
unshifted and shifted points lie in the continuity set. -/
theorem continuousOn_differenceQuotientError
    {K K' : Set (ℝ × ℝ)} {Z W : ℝ × ℝ → ℝ} {h : ℝ}
    (hh : h ≠ 0) (hK' : K' ⊆ K)
    (hshift : Set.MapsTo (fun p : ℝ × ℝ => (p.1, p.2 + h)) K' K)
    (hZ : ContinuousOn Z K) (hW : ContinuousOn W K') :
    ContinuousOn (differenceQuotientError Z W h) K' := by
  have hs : Continuous fun p : ℝ × ℝ => (p.1, p.2 + h) := by fun_prop
  have hq : ContinuousOn (fun p : ℝ × ℝ => (Z (p.1, p.2 + h) - Z p) / h) K' := by
    have hn : ContinuousOn (fun p : ℝ × ℝ => Z (p.1, p.2 + h) - Z p) K' :=
      (hZ.comp hs.continuousOn hshift).sub (hZ.mono hK')
    exact hn.div continuousOn_const (fun _ _ => hh)
  have he : ContinuousOn
      (fun p : ℝ × ℝ => (Z (p.1, p.2 + h) - Z p) / h - W p) K' := hq.sub hW
  change ContinuousOn (fun p => (Z (p.1, p.2 + h) - Z p) / h - W p) K'
  exact he

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1096), Grönwall sublemma: if the error
obeys the source's integral inequality on a characteristic segment, then it
obeys the exponential bound. -/
theorem differenceQuotient_error_bound {E : ℝ → ℝ} {u₁ M ε : ℝ}
    (hE : ContinuousOn E (Icc 0 u₁)) (hM : 0 ≤ M)
    (hineq : ∀ u ∈ Icc 0 u₁,
      |E u| ≤ ε + M * ∫ s in 0..u, |E s|) :
    ∀ u ∈ Icc 0 u₁, |E u| ≤ ε * Real.exp (M * u) := by
  have habs : ContinuousOn (fun u => |E u|) (Icc 0 u₁) := continuous_abs.comp_continuousOn hE
  have hgr := CriticalCollapse.Ext.gronwall_integral_const
    (f := fun u => |E u|) (t₀ := 0) (t₁ := u₁) (A := ε) (κ := M)
    habs hM (by
      intro u hu
      simpa [intervalIntegral.integral_const_mul, mul_comm] using hineq u hu)
  intro u hu
  have h := hgr u hu
  simpa using h

/-- MG-W3V#dv3phi/route-difference-quotients
( L1093–L1096), final Grönwall sublemma: the
source's `ε_h → 0` and integral error bounds imply uniform convergence to zero. -/
theorem differenceQuotient_error_uniform_tendsto_zero
    {E : ℝ → (ℝ × ℝ) → ℝ} {u₁ M : ℝ} {V : Set ℝ} (hM : 0 ≤ M)
    {l : Filter ℝ} (ε : ℝ → ℝ) (hε₀ : ∀ᶠ h in l, 0 ≤ ε h)
    (hE : ∀ᶠ h in l, ContinuousOn (E h) (Icc 0 u₁ ×ˢ V))
    (hineq : ∀ᶠ h in l, ∀ u ∈ Icc 0 u₁, ∀ v ∈ V,
      |E h (u, v)| ≤ ε h + M * ∫ s in 0..u, |E h (s, v)|)
    (hlim : Tendsto ε l (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ h in l, ∀ u ∈ Icc 0 u₁, ∀ v ∈ V, |E h (u, v)| < δ := by
  intro δ hδ
  have hC : 0 < Real.exp (M * u₁) := Real.exp_pos _
  have hsmall : ∀ᶠ h in l, ε h < δ / Real.exp (M * u₁) :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hε₀, hineq, hsmall, hE] with h hhε hhineq hhsmall hhE
  intro u hu v hv
  have hsection : ContinuousOn (fun t => E h (t, v)) (Icc 0 u₁) := by
    have hc : ContinuousOn (fun t : ℝ => (t, v)) (Icc 0 u₁) :=
      continuousOn_id.prodMk continuousOn_const
    have hm : Set.MapsTo (fun t : ℝ => (t, v)) (Icc 0 u₁) (Icc 0 u₁ ×ˢ V) := by
      intro t ht
      exact ⟨ht, hv⟩
    exact hhE.comp hc hm
  have hbound := differenceQuotient_error_bound hsection hM (fun t ht => hhineq t ht v hv)
  have huExp : Real.exp (M * u) ≤ Real.exp (M * u₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hM)
  have hmul : ε h * Real.exp (M * u₁) < δ :=
    (lt_div_iff₀ hC).mp hhsmall
  calc
    |E h (u, v)| ≤ ε h * Real.exp (M * u) := hbound u hu
    _ ≤ ε h * Real.exp (M * u₁) := mul_le_mul_of_nonneg_left huExp hhε
    _ < δ := hmul

end W3V3
end CriticalCollapse
