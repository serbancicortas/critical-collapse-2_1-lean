module

public import CriticalCollapse.Proofs.Ode4.JetCalculus
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Calc.Schwarz

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L282): a nondegenerate rectangle has
unique within-domain derivatives and is accumulated by its interior, including its edges. -/
theorem bn08_rectangle_calculus {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial) :
    UniqueDiffOn ℝ (I ×ˢ J) ∧ I ×ˢ J ⊆ closure (interior (I ×ˢ J)) := by
  have hconv : Convex ℝ (I ×ˢ J) := hI.convex.prod hJ.convex
  have hint : (interior (I ×ˢ J)).Nonempty := by
    rw [interior_prod_eq]
    exact (Calc.interior_nonempty_of_ordConnected hI hIn).prod
      (Calc.interior_nonempty_of_ordConnected hJ hJn)
  refine ⟨uniqueDiffOn_convex hconv hint, ?_⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
  exact subset_closure

/-- Graph node BN-08 (BRANCH-NEGATIVE L280): Schwarz gives the tangential
derivative of the highest transverse jet even though that jet is only continuous on the
rectangle. Here g and its tangential source are C1; no second full derivative of g is needed. -/
theorem bn08_schwarz_transport {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    {g F : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (I ×ˢ J)) (hF : ContDiffOn ℝ 1 F (I ×ˢ J))
    (heq : EqOn (partialU (I ×ˢ J) g) F (I ×ˢ J)) :
    ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun y => partialV (I ×ˢ J) g (y, p.2))
        (partialV (I ×ˢ J) F p) I p.1 := by
  have hD := (bn08_rectangle_calculus hI hJ hIn hJn).1
  have dg := hg.differentiableOn (by norm_num)
  have dF := hF.differentiableOn (by norm_num)
  apply Calc.b0Schwarz_mixedPartials hI hJ hJn hg.continuousOn hF.continuousOn
    (DoubleNull.contDiffOn_partialV (n := 0) hg hD).continuousOn
    (DoubleNull.contDiffOn_partialV (n := 0) hF hD).continuousOn
  · intro p hp
    simpa only [heq hp] using Calc.hasDerivWithinAt_slice_partialU hp.2 (dg p hp)
  · intro p hp
    exact Calc.hasDerivWithinAt_slice_partialV hp.1 (dg p hp)
  · intro p hp
    exact Calc.hasDerivWithinAt_slice_partialV hp.1 (dF p hp)

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L280): if a C(j+2) field has a C(j+1)
mixed derivative M, its top transverse jet has a tangential slice derivative equal to the
(j+1)-st transverse derivative of M. In particular j=1 handles C3 scalar/lapse fields,
and j=2 handles the C4 radius. -/
theorem bn08_top_transverse_transport {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (j : ℕ) {f M : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + 2 : ℕ) f (I ×ˢ J))
    (hM : ContDiffOn ℝ (j + 1 : ℕ) M (I ×ˢ J))
    (heq : EqOn (partialU (I ×ˢ J) (partialV (I ×ˢ J) f)) M (I ×ˢ J)) :
    ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun y => (partialV (I ×ˢ J))^[j + 2] f (y, p.2))
        ((partialV (I ×ˢ J))^[j + 1] M p) I p.1 := by
  rcases bn08_rectangle_calculus hI hJ hIn hJn with ⟨hD, hcl⟩
  have hfV : ContDiffOn ℝ (j + 1 : ℕ) (partialV (I ×ˢ J) f) (I ×ˢ J) :=
    Calc.contDiffOn_partialV hD (by simpa [Nat.add_assoc] using hf)
  have hg : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[j] (partialV (I ×ˢ J) f)) (I ×ˢ J) :=
    Calc.contDiffOn_iterate_partialV hD j 1 (by simpa [Nat.add_comm] using hfV)
  have hF : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[j] M) (I ×ˢ J) :=
    Calc.contDiffOn_iterate_partialV hD j 1 (by simpa [Nat.add_comm] using hM)
  have hcomm := Calc.iterate_partialV_partialU_comm hD hcl j hfV
  have heq' : EqOn
      (partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[j] (partialV (I ×ˢ J) f)))
      ((partialV (I ×ˢ J))^[j] M) (I ×ˢ J) := by
    intro p hp
    exact (hcomm hp).symm.trans (Calc.iterate_partialV_congr j heq hp)
  have h := bn08_schwarz_transport hI hJ hIn hJn hg hF heq'
  intro p hp
  have hiter (g : ℝ × ℝ → ℝ) : partialV (I ×ˢ J) ((partialV (I ×ˢ J))^[j] g) =
      (partialV (I ×ˢ J))^[j] (partialV (I ×ˢ J) g) := by
    exact (Function.iterate_succ_apply' (partialV (I ×ˢ J)) j g).symm.trans
      (Function.iterate_succ_apply (partialV (I ×ˢ J)) j g)
  simpa only [Function.iterate_succ_apply, hiter] using h p hp

/-- BN-08 (BRANCH-NEGATIVE L278): the right side of wave-phi divided by 2r on
a regular segment. This is an unfrozen analytic expression in the frozen null partials. -/
noncomputable def bn08PhiSource (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) / (2 * r p)

/-- BN-08 (BRANCH-NEGATIVE L278): the right side of the log-lapse wave equation. -/
noncomputable def bn08LogSource (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -partialU D φ p * partialV D φ p + Λ * Ω2 p / 2

/-- BN-08 (BRANCH-NEGATIVE L278): the right side of the radius wave equation. -/
noncomputable def bn08RadiusSource (Λ : ℝ) (Ω2 r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => Λ * Ω2 p * r p / 2

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L280): the PDE right sides have the
regularity needed by Schwarz at the top transverse order, and equal the actual frozen
mixed derivatives. Positivity of r is precisely the regular-segment hypothesis. -/
theorem bn08_sources
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hrpos : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ 3 φ D ∧ ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) D ∧
    ContDiffOn ℝ 4 r D ∧
    ContDiffOn ℝ 2 (bn08PhiSource D r φ) D ∧
    ContDiffOn ℝ 2 (bn08LogSource Λ D Ω2 φ) D ∧
    ContDiffOn ℝ 3 (bn08RadiusSource Λ Ω2 r) D ∧
    EqOn (partialU D (partialV D φ)) (bn08PhiSource D r φ) D ∧
    EqOn (partialU D (partialV D (fun p => Real.log (Ω2 p)))) (bn08LogSource Λ D Ω2 φ) D ∧
    EqOn (partialU D (partialV D r)) (bn08RadiusSource Λ Ω2 r) D := by
  obtain ⟨_, hD, hΩ, hr, hφ, hΩpos, heqs⟩ := hsol
  have hΩ3 : ContDiffOn ℝ 3 Ω2 D := hΩ.of_le (by exact_mod_cast hk)
  have hr4 : ContDiffOn ℝ 4 r D := hr.of_le (by exact_mod_cast (show 4 ≤ k + 1 by omega))
  have hφ3 : ContDiffOn ℝ 3 φ D := hφ.of_le (by exact_mod_cast hk)
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr4.of_le (by norm_num)
  have hΩ2 : ContDiffOn ℝ 2 Ω2 D := hΩ3.of_le (by norm_num)
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ3 hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ3 hD
  have hru := DoubleNull.contDiffOn_partialU (n := 2) hr3 hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 2) hr3 hD
  refine ⟨hφ3, hΩ3.log (fun p hp => (hΩpos p hp).ne'), hr4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hru.mul hQ).add (hrv.mul hP)).neg.div (contDiffOn_const.mul hr2)
      (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  · exact (hP.neg.mul hQ).add ((contDiffOn_const.mul hΩ2).div_const 2)
  · exact ((contDiffOn_const.mul hΩ3).mul hr3).div_const 2
  · intro p hp
    have hw := (heqs p hp).1
    dsimp [bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
    linear_combination hw
  · intro p hp
    have hw := (heqs p hp).2.2.1
    dsimp [bn08LogSource]
    linarith
  · intro p hp
    have hw := (heqs p hp).2.1
    dsimp [bn08RadiusSource]
    linarith

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L280): the top transverse jets of
phi and log Omega2 through order three and r through order four solve the tangential
transport equations on each closed side, including one-sided endpoints. -/
theorem bn08_top_solution_transport {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ) (hk : 3 ≤ k)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun y => (partialV (I ×ˢ J))^[3] φ (y, p.2))
        ((partialV (I ×ˢ J))^[2] (bn08PhiSource (I ×ˢ J) r φ) p) I p.1 ∧
      HasDerivWithinAt (fun y => (partialV (I ×ˢ J))^[3] (fun q => Real.log (Ω2 q)) (y, p.2))
        ((partialV (I ×ˢ J))^[2] (bn08LogSource Λ (I ×ˢ J) Ω2 φ) p) I p.1 ∧
      HasDerivWithinAt (fun y => (partialV (I ×ˢ J))^[4] r (y, p.2))
        ((partialV (I ×ˢ J))^[3] (bn08RadiusSource Λ Ω2 r) p) I p.1 := by
  rcases bn08_sources hsol hk hrpos with ⟨hφ, hω, hr, hF, hG, hH, heφ, heω, her⟩
  intro p hp
  exact ⟨bn08_top_transverse_transport hI hJ hIn hJn 1 hφ hF heφ p hp,
    bn08_top_transverse_transport hI hJ hIn hJn 1 hω hG heω p hp,
    bn08_top_transverse_transport hI hJ hIn hJn 2 hr hH her p hp⟩

/-- Graph node BN-08 (BRANCH-NEGATIVE L278-L280): all tangential slice derivatives
of the first, second and third transverse scalar/log-lapse jets. The mixed derivatives
are the actual frozen partials; their extra regularity is supplied by the PDE. -/
theorem bn08_solution_transverse_derivatives {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ) (hk : 3 ≤ k)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let ω := fun q => Real.log (Ω2 q)
    ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun y => V φ (y, p.2)) (U (V φ) p) I p.1 ∧
      HasDerivWithinAt (fun y => V (V φ) (y, p.2)) (V (U (V φ)) p) I p.1 ∧
      HasDerivWithinAt (fun y => V (V (V φ)) (y, p.2)) (V (V (U (V φ))) p) I p.1 ∧
      HasDerivWithinAt (fun y => V ω (y, p.2)) (U (V ω) p) I p.1 ∧
      HasDerivWithinAt (fun y => V (V ω) (y, p.2)) (V (U (V ω)) p) I p.1 ∧
      HasDerivWithinAt (fun y => V (V (V ω)) (y, p.2)) (V (V (U (V ω))) p) I p.1 := by
  rcases bn08_sources hsol hk hrpos with ⟨hφ, hω, _, hF, hG, _, heφ, heω, _⟩
  have hD := hsol.2.1
  have hM : ContDiffOn ℝ 2 (partialU (I ×ˢ J) (partialV (I ×ˢ J) φ)) (I ×ˢ J) :=
    hF.congr (fun p hp => heφ hp)
  have hN : ContDiffOn ℝ 2
      (partialU (I ×ˢ J) (partialV (I ×ˢ J) (fun q => Real.log (Ω2 q)))) (I ×ˢ J) :=
    hG.congr (fun p hp => heω hp)
  dsimp only
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Calc.hasDerivWithinAt_slice_partialU hp.2
      ((DoubleNull.contDiffOn_partialV (n := 2) hφ hD).differentiableOn (by norm_num) p hp)
  · exact bn08_top_transverse_transport hI hJ hIn hJn 0 (hφ.of_le (by norm_num))
      (hM.of_le (by norm_num)) (fun _ _ => rfl) p hp
  · exact bn08_top_transverse_transport hI hJ hIn hJn 1 hφ hM (fun _ _ => rfl) p hp
  · exact Calc.hasDerivWithinAt_slice_partialU hp.2
      ((DoubleNull.contDiffOn_partialV (n := 2) hω hD).differentiableOn (by norm_num) p hp)
  · exact bn08_top_transverse_transport hI hJ hIn hJn 0 (hω.of_le (by norm_num))
      (hN.of_le (by norm_num)) (fun _ _ => rfl) p hp
  · exact bn08_top_transverse_transport hI hJ hIn hJn 1 hω hN (fun _ _ => rfl) p hp

end CriticalCollapse.Ode4
