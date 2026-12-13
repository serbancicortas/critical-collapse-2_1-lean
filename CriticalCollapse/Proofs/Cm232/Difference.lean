module

public import CriticalCollapse.Proofs.Cm232.Wave

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Graph node P:main-proposition-exterior-region#difference-system
(L2176–2179): the predecessor's log-lapse matching gives matching of the
squared lapses, with the same number of classical within-domain jets. -/
theorem lapse_jets_of_log {I J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) {k : ℕ} {Ωδ Ωε : ℝ × ℝ → ℝ}
    (hδ : ContDiffOn ℝ k Ωδ (I ×ˢ J)) (hε : ContDiffOn ℝ k Ωε (I ×ˢ J))
    (hpδ : ∀ p ∈ I ×ˢ J, 0 < Ωδ p) (hpε : ∀ p ∈ I ×ˢ J, 0 < Ωε p)
    {u V : ℝ} (hu : u ∈ I) (hV : V ∈ J)
    (he : ∀ j ≤ k,
      ((partialV (I ×ˢ J))^[j] (fun p => Real.log (Ωδ p))) (u,V) =
      ((partialV (I ×ˢ J))^[j] (fun p => Real.log (Ωε p))) (u,V)) :
    ∀ j ≤ k, ((partialV (I ×ˢ J))^[j] Ωδ) (u,V) =
      ((partialV (I ×ˢ J))^[j] Ωε) (u,V) := by
  have hlogδ := hδ.log (fun p hp => (hpδ p hp).ne')
  have hlogε := hε.log (fun p hp => (hpε p hp).ne')
  have hlog := (Bnc04b.auxiliaryNormal_jets_iff hJ hJ hD hD hu hV hV hlogδ hlogε).mp he
  have hzero : Ωδ (u,V) = Ωε (u,V) := by
    have hh := congrArg Real.exp (he 0 (Nat.zero_le k))
    simpa only [Function.iterate_zero, id_eq, Real.exp_log (hpδ (u,V) ⟨hu,hV⟩),
      Real.exp_log (hpε (u,V) ⟨hu,hV⟩)] using hh
  have hjets := Bnc04b.auxiliaryJets_lapseInitial hJ hJ hV hV
    (hδ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu,hv⟩))
    (hε.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨hu,hv⟩))
    (fun v hv => hpδ (u,v) ⟨hu,hv⟩) (fun v hv => hpε (u,v) ⟨hu,hv⟩) hzero hlog
  exact (Bnc04b.auxiliaryNormal_jets_iff hJ hJ hD hD hu hV hV hδ hε).mpr hjets

/-- Graph node P:main-proposition-exterior-region#difference-system
(main-2026-12-04.tex L2172–2193): the three literal differences, vanishing
normal jets in the source order, the outgoing renormalized datum, and the
commuted difference equation with the source forcing. The two matching-jet
premises are exactly the predecessor's conclusions for delta and epsilon;
the outgoing scalar premise is D51's Taylor datum. Solutions are restricted
to their common exterior rectangle. No differentiated wave equation or
extra smoothness premise is used, and no constants are introduced. -/
theorem mainPropositionExteriorRegion_differenceSystem
    {k : ℕ} {Λ a δ ε T S : ℝ} {Ω r φ Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (_hδ : 0 < δ) (_hδε : δ < ε) (hεin : ε < -a) (hT : 0 < T)
    (hsolδ : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsolε : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p)
    (hjetsδ : ∀ u ∈ Icc a (-ε),
      (∀ j ≤ k+1, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] rδ) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] r) (u,0)) ∧
      (∀ j ≤ k, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j]
          (fun p => Real.log (Ωδ p))) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j]
          (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ k, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φδ) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)))
    (hjetsε : ∀ u ∈ Icc a (-ε),
      (∀ j ≤ k+1, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] rε) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] r) (u,0)) ∧
      (∀ j ≤ k, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j]
          (fun p => Real.log (Ωε p))) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j]
          (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ k, ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] φε) (u,0) =
        ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] φ) (u,0)))
    (hTaylor : ∀ V ∈ Icc 0 T, φε (-ε,V) = Ode.taylorPoly k
      (fun j => ((partialV (Icc a (-ε) ×ˢ Icc (-S) 0))^[j] φ) (-ε,0)) V) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let B := Icc a (-ε) ×ˢ Icc (-S) 0
    let Φ := fun p => φδ p - φε p
    let R := fun p => rδ p - rε p
    let L := fun p => Ωδ p - Ωε p
    (∀ p, Φ p = φδ p - φε p ∧ R p = rδ p - rε p ∧ L p = Ωδ p - Ωε p) ∧
    (∀ u ∈ Icc a (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] R) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] L) (u,0) = 0)) ∧
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k B φ φδ (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * mixedV (Icc a (-ε)) D (i+1) Φ p +
        partialU D rδ p / rδ p * ((partialV D)^[i+1] Φ) p +
        partialV D rδ p / rδ p * mixedV (Icc a (-ε)) D i Φ p =
        ((partialV D)^[i] (differenceForcing D rδ rε φε)) p -
          waveCommutator (Icc a (-ε)) D rδ Φ i p) := by
  dsimp only
  have hab : a < -ε := by linarith
  have hIn : (Icc a (-ε)).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,-ε,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc (0 : ℝ) T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  refine ⟨fun p => ⟨rfl,rfl,rfl⟩, ?_, ?_, ?_⟩
  · intro u hu
    have hΩ := lapse_jets_of_log (uniqueDiffOn_Icc hT) hsolδ.2.1
      hsolδ.2.2.1 hsolε.2.2.1 hsolδ.2.2.2.2.2.1 hsolε.2.2.2.2.2.1 hu h0
      (fun j hj => ((hjetsδ u hu).2.1 j hj).trans ((hjetsε u hu).2.1 j hj).symm)
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [normal_sub hsolδ.2.1 j (hsolδ.2.2.2.2.1.of_le (by exact_mod_cast hj))
        (hsolε.2.2.2.2.1.of_le (by exact_mod_cast hj)) (x := (u,0)) ⟨hu,h0⟩]
      dsimp only
      rw [(hjetsδ u hu).2.2 j hj, (hjetsε u hu).2.2 j hj, sub_self]
    · intro j hj
      rw [normal_sub hsolδ.2.1 j (hsolδ.2.2.2.1.of_le (by exact_mod_cast hj))
        (hsolε.2.2.2.1.of_le (by exact_mod_cast hj)) (x := (u,0)) ⟨hu,h0⟩]
      dsimp only
      rw [(hjetsδ u hu).1 j hj, (hjetsε u hu).1 j hj, sub_self]
    · intro j hj
      rw [normal_sub hsolδ.2.1 j (hsolδ.2.2.1.of_le (by exact_mod_cast hj))
        (hsolε.2.2.1.of_le (by exact_mod_cast hj)) (x := (u,0)) ⟨hu,h0⟩]
      dsimp only
      rw [hΩ j hj, sub_self]
  · intro V hV
    rw [hTaylor V hV]
    rfl
  · intro i hi p hp
    exact difference_commuted ordConnected_Icc ordConnected_Icc hIn hJn
      hsolδ hsolε hrδ hrε hi hp

end CriticalCollapse.Cm232
