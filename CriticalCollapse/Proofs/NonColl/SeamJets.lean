module

public import CriticalCollapse.Proofs.Ode4.BN08ThirdMatching
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Ode4

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.3, Step 0): normal trace
matching gives every mixed trace through the same total order. This
uses the frozen within-domain partials on each closed side; no extra
mixed-jet hypothesis or higher full regularity is required. -/
theorem seamC3RI_mixedTraceMatching
    {I J K : Set ℝ} {vStar : ℝ} {k : ℕ} {f g : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hK : K.OrdConnected) (hKn : K.Nontrivial)
    (hvJ : vStar ∈ J) (hvK : vStar ∈ K)
    (hf : ContDiffOn ℝ k f (I ×ˢ J)) (hg : ContDiffOn ℝ k g (I ×ˢ K))
    (hnormal : ∀ j ≤ k, ∀ u ∈ I,
      ((partialV (I ×ˢ J))^[j] f) (u,vStar) =
        ((partialV (I ×ˢ K))^[j] g) (u,vStar)) :
    ∀ i j, i+j ≤ k → ∀ u ∈ I,
      ((partialU (I ×ˢ J))^[i] ((partialV (I ×ˢ J))^[j] f)) (u,vStar) =
        ((partialU (I ×ˢ K))^[i] ((partialV (I ×ˢ K))^[j] g)) (u,vStar) := by
  have hDL := (Calc.uniqueDiffOn_of_ordConnected hI hIn).prod
    (Calc.uniqueDiffOn_of_ordConnected hJ hJn)
  have hDR := (Calc.uniqueDiffOn_of_ordConnected hI hIn).prod
    (Calc.uniqueDiffOn_of_ordConnected hK hKn)
  intro i
  induction i with
  | zero =>
    intro j hj u hu
    exact hnormal j (by simpa using hj) u hu
  | succ i ih =>
    intro j hj u hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Calc.partialU_edge_eq hI hIn hu hvJ hvK
    · have hfj := Calc.contDiffOn_iterate_partialV hDL j (1+i)
        (hf.of_le (by exact_mod_cast (show 1+i+j ≤ k by omega)))
      exact (GGGou2.contDiffOn_iterate_partialU hDL i 1 hfj).differentiableOn
        one_ne_zero (u,vStar) ⟨hu,hvJ⟩
    · have hgj := Calc.contDiffOn_iterate_partialV hDR j (1+i)
        (hg.of_le (by exact_mod_cast (show 1+i+j ≤ k by omega)))
      exact (GGGou2.contDiffOn_iterate_partialU hDR i 1 hgj).differentiableOn
        one_ne_zero (u,vStar) ⟨hu,hvK⟩
    · exact ih j (by omega)

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.3), finite-order PDE provider:
on any compact positive-radius ray with the source's two closed-side
solutions and regular-segment seed, all scalar/log-lapse normal jets
through three, radius normal jets through four, and all mixed jets
through total order three match. The landed BN-08 commuted equations
and top-order Schwarz transport discharge the induction. Instantiating
the side solutions and seed from the full regional/BN-07 inputs remains
the physical-domain assembly obligation. -/
theorem seamC3RI_finiteJetMatching {Λ τ : ℝ} (N : NullInterface Λ)
    (hτ : τ ∈ Icc N.a N.b) (hseed : N.InitialJets τ) :
    let DL := Icc N.a N.b ×ˢ N.J
    let DR := Icc N.a N.b ×ˢ N.K
    let L := fun q => Real.log (N.left.Ω2 q)
    let R := fun q => Real.log (N.right.Ω2 q)
    (∀ j ≤ 3, ∀ u ∈ Icc N.a N.b,
      ((partialV DL)^[j] N.left.φ) (u,N.x0) =
        ((partialV DR)^[j] N.right.φ) (u,N.x0)) ∧
    (∀ j ≤ 3, ∀ u ∈ Icc N.a N.b,
      ((partialV DL)^[j] L) (u,N.x0) = ((partialV DR)^[j] R) (u,N.x0)) ∧
    (∀ j ≤ 4, ∀ u ∈ Icc N.a N.b,
      ((partialV DL)^[j] N.left.r) (u,N.x0) =
        ((partialV DR)^[j] N.right.r) (u,N.x0)) ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc N.a N.b,
      ((partialU DL)^[i] ((partialV DL)^[j] N.left.φ)) (u,N.x0) =
        ((partialU DR)^[i] ((partialV DR)^[j] N.right.φ)) (u,N.x0)) ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc N.a N.b,
      ((partialU DL)^[i] ((partialV DL)^[j] L)) (u,N.x0) =
        ((partialU DR)^[i] ((partialV DR)^[j] R)) (u,N.x0)) ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc N.a N.b,
      ((partialU DL)^[i] ((partialV DL)^[j] N.left.r)) (u,N.x0) =
        ((partialU DR)^[i] ((partialV DR)^[j] N.right.r)) (u,N.x0)) := by
  have hnorm := bn08_normalJets N hτ hseed
  have hφ := fun j (hj : j ≤ 3) u hu => (hnorm u hu).1 j hj
  have hr := fun j (hj : j ≤ 4) u hu => (hnorm u hu).2.2 j hj
  have hlog : ∀ j ≤ 3, ∀ u ∈ Icc N.a N.b,
      ((partialV (Icc N.a N.b ×ˢ N.J))^[j] (fun q => Real.log (N.left.Ω2 q))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun q => Real.log (N.right.Ω2 q))) (u,N.x0) := by
    intro j hj u hu
    obtain ⟨_, _, h1, _, h2⟩ := bn08_secondJets N hτ hseed u hu
    have h3 := (bn08_thirdJets N hτ hseed u hu).2
    interval_cases j
    · exact congrArg Real.log (N.lapse u hu)
    · exact h1
    · exact h2
    · exact h3
  have hIn : (Icc N.a N.b).Nontrivial :=
    ⟨N.a, left_mem_Icc.mpr N.ab.le, N.b, right_mem_Icc.mpr N.ab.le, N.ab.ne⟩
  have hmixed := @seamC3RI_mixedTraceMatching (Icc N.a N.b) N.J N.K N.x0 3
  refine ⟨hφ, hlog, hr, ?_, ?_, ?_⟩
  · exact hmixed ordConnected_Icc hIn N.ordJ N.nontrivJ N.ordK N.nontrivK N.memJ N.memK
      N.left.solution.2.2.2.2.1 N.right.solution.2.2.2.2.1 hφ
  · exact hmixed ordConnected_Icc hIn N.ordJ N.nontrivJ N.ordK N.nontrivK N.memJ N.memK
      (N.left.solution.2.2.1.log (fun p hp => (N.left.solution.2.2.2.2.2.1 p hp).ne'))
      (N.right.solution.2.2.1.log (fun p hp => (N.right.solution.2.2.2.2.2.1 p hp).ne')) hlog
  · exact hmixed ordConnected_Icc hIn N.ordJ N.nontrivJ N.ordK N.nontrivK N.memJ N.memK
      (N.left.solution.2.2.2.1.of_le (by norm_num))
      (N.right.solution.2.2.2.1.of_le (by norm_num)) (fun j hj => hr j (by omega))

end CriticalCollapse.NonColl
