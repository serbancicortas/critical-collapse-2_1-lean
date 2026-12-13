module

public import CriticalCollapse.Proofs.Mgp282.WeightedTransport
public import CriticalCollapse.Proofs.Mgp282.WeightedFields
public import CriticalCollapse.Proofs.Mgp282.StepC
public import CriticalCollapse.Proofs.Mgp282.Potential

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 MeasureTheory

/-- Graph node MG-PSI-REG#stepCD, Step D (MASS-GAP L609–625): the
weighted transport equation in distributions. The expression
`2∂_u g - ∂_r(γ̄ g) + (∂_rγ̄)g` is precisely `2n(g)` for a continuous
g and a C² coefficient. It is stated in divergence form to give its
standard distributional meaning directly, without fourth derivatives. -/
theorem mgPsiRegStepD {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    2 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U g) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (regularDist U (fun q => gb q * g q)) +
      regularDist U (fun q => partialV U gb q * g q) =
      regularDist U (sourceH Λ U gb gam X w) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let p := psi U w
  let g := partialV U p
  let lam : ℝ × ℝ → ℝ := fun q => Real.sqrt q.2
  let F : ℝ × ℝ → ℝ := fun q => q.2 * gb q * partialV U w q
  let C : ℝ × ℝ → ℝ := fun q => (partialV U gb q - gb q / (2 * q.2)) * p q
  let e : ℝ × ℝ → ℝ := fun q =>
    (partialV U gb q - gb q / q.2) * g q +
      (partialV U (partialV U gb) q - partialV U gb q / q.2 +
        3 * gb q / (4 * q.2 ^ 2)) * p q
  let J : ℝ × ℝ → ℝ := fun q => q.2 ^ (-1 / 2 : ℝ) * sourceG U gb X q
  have hu : UniqueDiffOn ℝ U := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hr : ∀ q ∈ U, 0 < q.2 := by
    rintro _ ⟨a, ha, rfl⟩
    have hz := h.2.2.2.2.2.2.1 a (hP ha.1)
    exact lt_of_le_of_ne hz.1 (fun he => ha.2 (hz.2.mp he.symm))
  have hr0 : ∀ q ∈ U, q.2 ≠ 0 := fun q hq => (hr q hq).ne'
  obtain ⟨_, _, _, _, _, hwr, _, _, hwu, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hg2 : ContDiffOn ℝ 2 gb U := (mgPsiRegStepA_geometry hΛ h hP hpast hv hSU).1
  have hg1 : ContDiffOn ℝ 1 gb U := hg2.of_le (by norm_num)
  have hgr1 := DoubleNull.contDiffOn_partialV (n := 1) hg2 hu
  have hgrr := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hgr1) hu).continuousOn
  have hwr1 : ContDiffOn ℝ 1 (partialV U w) U := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hwr.1 0
      (contDiffOn_zero.2 hwu) (contDiffOn_zero.2 hwr.2)
  have hp1 : ContDiffOn ℝ 1 p U := psi_contDiffOn_one hr hwr1
  have hgcont : ContinuousOn g U := (psi_regular hu hwr.1 hwr.2).2
  have hG := (mgPsiRegStepA hΛ h hf hP hpast hv hSU).2.1.2
  have hlam : ContDiffOn ℝ (⊤ : ℕ∞) lam U := contDiffOn_snd.sqrt hr0
  have hlu : ∀ q ∈ interior U, fderiv ℝ lam q (1, 0) = 0 := by
    intro q hq
    simpa only [partialU, fderivWithin_univ, lam] using
      sqrt_partialU (uniqueDiffOn_univ q (mem_univ q)) (hr q (interior_subset hq))
  have hblu : ∀ q ∈ interior U, fderiv ℝ (fun t => t.2 * lam t) q (1, 0) = 0 := by
    intro q hq
    have hsqrt : DifferentiableWithinAt ℝ lam univ q :=
      differentiableWithinAt_snd.sqrt (hr0 q (interior_subset hq))
    rw [← fderivWithin_univ (𝕜 := ℝ) (f := fun t => t.2 * lam t)]
    change partialU univ (fun t => t.2 * lam t) q = 0
    rw [DoubleNull.partialU_mul (uniqueDiffOn_univ q (mem_univ q)) differentiableWithinAt_snd hsqrt,
      radial_partialU (uniqueDiffOn_univ q (mem_univ q))]
    simp only [partialU, fderivWithin_univ]
    rw [hlu q hq]
    ring
  have elr : ∀ q ∈ interior U, fderiv ℝ lam q (0, 1) = 1 / (2 * Real.sqrt q.2) := by
    intro q hq
    simpa only [partialV, fderivWithin_univ, lam] using
      sqrt_partialV (uniqueDiffOn_univ q (mem_univ q)) (hr q (interior_subset hq))
  have hlr : ContinuousOn (fun q => fderiv ℝ lam q (0, 1)) (interior U) :=
    (continuousOn_const.div (continuousOn_const.mul hlam.continuousOn)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr q hq)).ne')).mono
        interior_subset |>.congr (fun q hq => elr q hq)
  have hC1 : ContDiffOn ℝ 1 C U :=
    (hgr1.sub (hg1.div (contDiffOn_const.mul contDiffOn_snd)
      (fun q hq => mul_ne_zero (by norm_num) (hr0 q hq)))).mul hp1
  have hCr : ContinuousOn (partialV U C) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hC1) hu).continuousOn
  have hEcont : ContinuousOn e U :=
    ((hgr1.continuousOn.sub (hg1.continuousOn.div continuous_snd.continuousOn hr0)).mul hgcont).add
      (((hgrr.sub (hgr1.continuousOn.div continuous_snd.continuousOn hr0)).add
        ((continuousOn_const.mul hg1.continuousOn).div
          (continuousOn_const.mul (continuous_snd.continuousOn.pow 2))
            (fun q hq => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr0 q hq))))).mul hp1.continuousOn)
  have hweight : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.2 ^ (-1 / 2 : ℝ)) U :=
    contDiffOn_snd.rpow_const_of_ne hr0
  have hJcont : ContinuousOn J U := hweight.continuousOn.mul hG
  have hF : DifferentiableOn ℝ F U := fun q hq =>
    (differentiableWithinAt_snd.mul (hg2.differentiableOn (by norm_num) q hq)).mul (hwr.1 q hq)
  have hFr : ContinuousOn (partialV U F) U := (mgPsiRegStepB hΛ h hf hP hpast hv hSU).2.2.2.2.1
  have hStepC := mgPsiRegStepC hΛ h hf hP hpast hv hSU
  have hStepC' :
      3 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U (partialV U w)) +
      2 • distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0)
        (regularDist U (partialV U (partialV U w)))) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (regularDist U F)) = regularDist U J := by
    rw [regularDist_partialU hwr.1 hwu]
    exact hStepC
  have hres := weighted_transport_distribution (A := fun q => gb q * g q)
    (C := C) (g := g) (e := e) (J := J) (G := sourceG U gb X)
    (F := F) (Fr := partialV U F) (lam := lam) hwr.1.continuousOn hwr.2 hlam hlu hblu hlr hF hFr
    (fun _ _ => rfl) (hg1.continuousOn.mul hgcont) (hC1.differentiableOn (by norm_num)) hCr hEcont hJcont hG
    (fun q hq => psi_partialV_sqrt (hu q hq) (hr q hq) (hwr.1 q hq))
    (fun q hq => weighted_flux (hu q hq) (hr q hq) (hg2.differentiableOn (by norm_num) q hq) (hwr.1 q hq))
    (fun q hq => by
      rw [elr q hq]
      exact weighted_flux_error (hu q (interior_subset hq)) (hr q (interior_subset hq))
        (hg2.differentiableOn (by norm_num) q (interior_subset hq))
        (hgr1.differentiableOn (by norm_num) q (interior_subset hq)) (hwr.1 q (interior_subset hq)))
    (fun q hq => by
      change Real.sqrt q.2 * (q.2 ^ (-1 / 2 : ℝ) * sourceG U gb X q) = _
      have he : Real.sqrt q.2 * q.2 ^ (-1 / 2 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hr q hq)]
        norm_num
      rw [← mul_assoc, he, one_mul]) hStepC'
  rw [hres, ← regularDist_add (f := fun q => sourceG U gb X q + e q)
      (g := fun q => partialV U gb q * g q) (hG.add hEcont) (hgr1.continuousOn.mul hgcont)]
  apply regularDist_congr
  intro q hq
  have hpot := gammaBar_potential hΛ h hP hpast hv hSU q hq
  change partialV U gb q / q.2 - partialV U (partialV U gb) q =
    -|Λ| * gam q * q.2 ^ 2 * X q ^ 2 at hpot
  change sourceG U gb X q + e q + partialV U gb q * g q = sourceH Λ U gb gam X w q
  dsimp only [e, sourceH]
  change _ = -(gb q / q.2) * g q + 3 * gb q / (4 * q.2 ^ 2) * p q +
    2 * partialV U gb q * g q + |Λ| * gam q * q.2 ^ 2 * X q ^ 2 * p q + sourceG U gb X q
  have hpotp := congrArg (fun t : ℝ => t * p q) hpot
  nlinarith only [hpotp]

end CriticalCollapse.Mgp282
