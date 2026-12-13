module

public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull

/-- RR-64-B2-SIDES and RR-F1-CH-DEF (RR-64-B-C23 §5.5(iii)).
The source integral coordinate is a fourth-order diffeomorphism on any
smooth side, open or closed where the stated regularity is available.
The integral retains its normalization at the end of the whole strip. -/
theorem firstStrip_correctedChart_sideDiffeo {H : ℝ → ℝ} {a b : ℝ} {J : Set ℝ}
    (hH : ContinuousOn H (Icc a b)) (hJ : J ⊆ Icc a b)
    (hOrd : J.OrdConnected) (hNt : J.Nontrivial) (hSmooth : ContDiffOn ℝ 3 H J) :
    let g := RrChainB.renormalizedV H b
    IsIncrDiffeoOn 4 g (Function.invFunOn g J) J (g '' J) ∧
      ∀ V ∈ J, derivWithin g J V = Real.exp (H V) := by
  intro g
  have hU := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hOrd hNt
  have hDeriv (V : ℝ) (hV : V ∈ J) :
      HasDerivWithinAt g (Real.exp (H V)) J V :=
    (RrChainB.rrF1ChDef_hasDerivWithinAt hH (hJ hV)).mono hJ
  have hExact (V : ℝ) (hV : V ∈ J) :
      derivWithin g J V = Real.exp (H V) :=
    (hDeriv V hV).derivWithin (hU V hV)
  have h4 : ContDiffOn ℝ 4 g J := by
    rw [show (4 : WithTop ℕ∞) = 3+1 by rfl,contDiffOn_succ_iff_derivWithin hU]
    exact ⟨fun V hV => (hDeriv V hV).differentiableWithinAt,
      by simp,hSmooth.exp.congr hExact⟩
  exact ⟨Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos hOrd hNt h4 (by norm_num)
    (fun V hV => (hExact V hV).symm ▸ Real.exp_pos _),hExact⟩

/-- RR-64-B2-SIDES, smooth-side solution carrier (RR-64-B-C23 §5.5(iii)).
The original classical solution gives the actual corrected solution on
the image of that side, with the exact lapse factor. GT-32 supplies the
equations and qualitative regularity on the image. -/
theorem firstStrip_solution_correctedChart_side {H : ℝ → ℝ} {a b Λ : ℝ}
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (Icc a b)) (hJ : J ⊆ Icc a b)
    (hOrd : J.OrdConnected) (hNt : J.Nontrivial) (hSmooth : ContDiffOn ℝ 3 H J)
    (hDJ : ∀ p ∈ D, p.2 ∈ J) (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let w := fun p : ℝ × ℝ => (p.1,gi p.2)
    let E := (fun p : ℝ × ℝ => (p.1,g p.2)) '' D
    let O := fun p => Ω (w p)/Real.exp (H (gi p.2))
    IsDoubleNullSolution 3 Λ E O (r ∘ w) (φ ∘ w) := by
  intro g gi w E O
  obtain ⟨hG,hG'⟩ := firstStrip_correctedChart_sideDiffeo hH hJ hOrd hNt hSmooth
  let R : IsNullReparam 4 id id g gi univ univ J (g '' J) D E := {
    hf := {
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ }
    hg := hG
    sub := fun p hp => ⟨mem_univ _,hDJ p hp⟩
    image := rfl }
  have hw (p : ℝ × ℝ) (hp : p ∈ D) : w (p.1,g p.2) = p :=
    Prod.ext rfl (hG.leftInvOn (hDJ p hp))
  apply (isDoubleNullSolution_reparam_iff (k := 3) (r := r ∘ w) (rb := r)
    (φ := φ ∘ w) (φb := φ) (Ω2 := O) (Ω2b := Ω) R
    (fun p hp => congrArg r (hw p hp))
    (fun p hp => congrArg φ (hw p hp)) ?_).mpr hSol
  intro p hp
  change Ω (w (p.1,g p.2))/Real.exp (H (gi (g p.2))) =
    Ω p/(derivWithin id univ p.1*derivWithin g J p.2)
  have hinv : gi (g p.2) = p.2 := hG.leftInvOn (hDJ p hp)
  have hderiv : derivWithin g J p.2 = Real.exp (H p.2) := hG' p.2 (hDJ p hp)
  simp only [hw p hp,hinv,hderiv,derivWithin_univ,deriv_id,one_mul]

/-- RR-64-B2-SIDES, physical-to-corrected chart (RR-64-B-C23 §2).
The negative real-power chart and the integral renormalization compose
to carry the primitive physical solution to the smooth corrected
side. The inverse field evaluation and both metric Jacobians are explicit. -/
theorem firstStrip_solution_powerAndCorrectedSide {H : ℝ → ℝ} {a b Λ β : ℝ}
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hβ : 0 < β) (hNeg : ∀ p ∈ D, p.2 < 0)
    (hH : ContinuousOn H (Icc a b)) (hJ : J ⊆ Icc a b)
    (hOrd : J.OrdConnected) (hNt : J.Nontrivial) (hSmooth : ContDiffOn ℝ 3 H J)
    (hDJ : ∀ p ∈ D, negativePowerChart β p.2 ∈ J)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart β⁻¹ (gi p.2))
    let E := (fun p : ℝ × ℝ => (p.1,g (negativePowerChart β p.2))) '' D
    let O := fun p => Ω (w p)/(β*(-(w p).2)^(β-1)*Real.exp (H (gi p.2)))
    IsDoubleNullSolution 3 Λ E O (r ∘ w) (φ ∘ w) := by
  intro g gi w E O
  have hPower := (negativePowerChart_solution_iff hβ hNeg 3).mpr hSol
  let D' := (fun p : ℝ × ℝ => (p.1,negativePowerChart β p.2)) '' D
  have hD' : ∀ p ∈ D', p.2 ∈ J := by
    rintro p ⟨p₀,hp₀,rfl⟩
    exact hDJ p₀ hp₀
  have hCorrect := firstStrip_solution_correctedChart_side hH hJ hOrd hNt hSmooth hD' hPower
  simpa only [D',image_image,Function.comp_def,div_div,g,gi,w,E,O] using hCorrect

end CriticalCollapse.EpsChainB
