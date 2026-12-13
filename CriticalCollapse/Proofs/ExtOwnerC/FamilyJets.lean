module

public import CriticalCollapse.Proofs.P51x289.Family
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P5IMP-DCONT, source-family interface step
(main-2026-12-04.tex L1947–1981): a compact portion of the positive
bottom cone has a positive-radius past collar inside the background.
Positivity on the cone follows from the actual auxiliary incoming data. -/
theorem exteriorFamily_positive_background_collar {k n : ℕ} {Λ κ C_H a T ε : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (hε : 0 < ε) (hεin : ε < -a) (hT : 0 ≤ T) :
    ∃ S : ℝ, 0 < S ∧ Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain ∧
      ∀ p ∈ Icc a (-ε) ×ˢ Icc (-S) 0, 0 < B.radius p := by
  have ha : a < -ε := by linarith
  obtain ⟨S₀,hS₀,hsub⟩ := B.collar (-ε) ⟨ha.le,neg_neg_of_pos hε⟩
  let u := fun s : ℝ => (projIcc a (-ε) ha.le s : ℝ)
  let v := fun t : ℝ => (projIcc (-S₀) 0 (by linarith) t : ℝ)
  let P := fun p : ℝ × ℝ => (u p.1,v p.2)
  have hP : Continuous P := by dsimp [P,u,v]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a (-ε) ×ˢ Icc (-S₀) 0 :=
    ⟨(projIcc a (-ε) ha.le p.1).property,(projIcc (-S₀) 0 (by linarith) p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a (-ε) ×ˢ Icc (-S₀) 0) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem ha.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem (show -S₀ ≤ (0:ℝ) by linarith) hp.2)
  let G := fun p => B.radius (P p)
  have hG : Continuous G := B.solution.2.2.2.1.continuousOn.comp_continuous hP (fun p => hsub (hPmem p))
  have hcone : Icc a (-ε) ×ˢ ({0} : Set ℝ) ⊆ {p | 0 < G p} := by
    intro p hp
    have hp0 : p.2 = 0 := mem_singleton_iff.mp hp.2
    have hpr : P p = p := hPeq p ⟨hp.1,by rw [hp0]; constructor <;> linarith⟩
    dsimp [G]
    rw [hpr]
    have hin := (F.incoming ε hε hεin p.1 hp.1).2.1
    have hpos := F.radius_pos ε hε hεin (p.1,0) ⟨hp.1,le_rfl,hT⟩
    rw [hin] at hpos
    simpa only [← hp0] using hpos
  obtain ⟨d,hd,hdsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (isOpen_lt continuous_const hG) hcone
  refine ⟨min S₀ (d/2),lt_min hS₀ (by linarith),?_,?_⟩
  · intro p hp
    apply hsub
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2,min_le_left S₀ (d/2)]⟩
  · intro p hp
    have hp₀ : p ∈ Icc a (-ε) ×ˢ Icc (-S₀) 0 :=
      ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2,min_le_left S₀ (d/2)]⟩
    have hmem : p ∈ Metric.thickening d (Icc a (-ε) ×ˢ ({0} : Set ℝ)) := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨(p.1,0),⟨hp.1,by simp⟩,?_⟩
      rw [Prod.dist_eq]
      simp only [dist_self,Real.dist_eq,sub_zero]
      have hv : |p.2| < d := by
        rw [abs_of_nonpos hp.2.2]
        linarith [hp.2.1,min_le_right S₀ (d/2)]
      exact max_lt hd hv
    have hh := hdsub hmem
    dsimp [G] at hh
    rwa [hPeq p hp₀] at hh

/-- Graph node P5IMP-DCONT, source-family jet step
(main-2026-12-04.tex L1947–1981): the actual auxiliary family has every
background normal jet on V=0, through k for scalar/log lapse and k+1
for radius. The landed all-order characteristic jet-transport theorem is
instantiated on a positive past collar. No matching jet is an input. -/
theorem exteriorAuxiliaryFamily_normalJets {k n : ℕ} {Λ κ C_H a T ε : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (hε : 0 < ε) (hεin : ε < -a) (hT : 0 < T) :
    ∀ u ∈ Icc a (-ε),
      (∀ j ≤ k+1, ((partialV (exteriorAux a ε T))^[j] (F.radius ε)) (u,0) =
        ((partialV B.domain)^[j] B.radius) (u,0)) ∧
      (∀ j ≤ k, ((partialV (exteriorAux a ε T))^[j] (fun p => Real.log (F.lapse ε p))) (u,0) =
        ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
      (∀ j ≤ k, ((partialV (exteriorAux a ε T))^[j] (F.scalar ε)) (u,0) =
        ((partialV B.domain)^[j] B.scalar) (u,0)) := by
  have ha : a < -ε := by linarith
  obtain ⟨S,hS,hsub,hpos⟩ := exteriorFamily_positive_background_collar B F hε hεin hT.le
  let D := exteriorAux a ε T
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (by linarith))
  have hsB := Model2.isDoubleNullSolution_mono B.solution hsub hQ
  have hsF := F.solution ε hε hεin
  let N : Bnc04b.AuxiliaryJetInterface k Λ := {
    a := a, b := -ε, x0 := 0, J := Icc 0 T, K := Icc (-S) 0,
    ab := ha, ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
    nontrivJ := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩,
    nontrivK := ⟨-S,⟨le_rfl,by linarith⟩,0,⟨by linarith,le_rfl⟩,by linarith⟩,
    memJ := ⟨le_rfl,hT.le⟩, memK := ⟨by linarith,le_rfl⟩,
    left := ⟨F.lapse ε,F.radius ε,F.scalar ε,hsF,F.radius_pos ε hε hεin⟩,
    right := ⟨B.lapse,B.radius,B.scalar,hsB,hpos⟩,
    lapse := fun u hu => (F.incoming ε hε hεin u hu).1,
    radius := fun u hu => (F.incoming ε hε hεin u hu).2.1,
    scalar := fun u hu => (F.incoming ε hε hεin u hu).2.2 }
  have hc (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (j : ℕ) (hj : j ≤ k) :
      iteratedDerivWithin j (fun V => f (-ε,V)) (Icc (-S) 0) 0 =
        ((partialV B.domain)^[j] f) (-ε,0) := by
    have hp : (-ε,0) ∈ Q := ⟨⟨ha.le,le_rfl⟩,by constructor <;> linarith⟩
    exact (GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc (by linarith)) hQ
      (show -ε ∈ Icc a (-ε) from ⟨ha.le,le_rfl⟩) j
      ((hf.mono hsub).of_le (by exact_mod_cast hj)) 0 hp.2).symm.trans
      (normal_subset hsub hQ B.solution.2.1 j (hf.of_le (by exact_mod_cast hj)) hp)
  have htφ : EqOn (fun V => N.left.φ (N.b,V))
      (Ode.taylorPoly k (fun j => iteratedDerivWithin j
        (fun V => N.right.φ (N.b,V)) N.K 0)) N.J := by
    intro V hV
    change F.scalar ε (-ε,V) = Ode.taylorPoly k
      (fun j => iteratedDerivWithin j (fun V => B.scalar (-ε,V)) (Icc (-S) 0) 0) V
    rw [F.outgoing_scalar ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hc B.scalar B.solution.2.2.2.2.1 j (by have := Finset.mem_range.mp hj; omega)]
    ring
  have htℓ : EqOn (fun V => Real.log (N.left.Ω2 (N.b,V)))
      (Ode.taylorPoly k (fun j => iteratedDerivWithin j
        (fun V => Real.log (N.right.Ω2 (N.b,V))) N.K 0)) N.J := by
    intro V hV
    change Real.log (F.lapse ε (-ε,V)) = Ode.taylorPoly k
      (fun j => iteratedDerivWithin j (fun V => Real.log (B.lapse (-ε,V))) (Icc (-S) 0) 0) V
    rw [F.outgoing_lapse ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hc (fun p => Real.log (B.lapse p))
      (B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne'))
      j (by have := Finset.mem_range.mp hj; omega)]
    ring
  have hrinit : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0) := by
    change partialV D (F.radius ε) (-ε,0) = partialV Q B.radius (-ε,0)
    rw [F.radius_initial_jet ε hε hεin]
    exact (Model2.partialV_subset hsub hQ
      (show (-ε,0) ∈ Q from ⟨⟨ha.le,le_rfl⟩,by constructor <;> linarith⟩)
      (B.solution.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
        (-ε,0) (hsub ⟨⟨ha.le,le_rfl⟩,by constructor <;> linarith⟩))).symm
  have hjets := Bnc04b.auxiliarySolutionsVanishingOnV0_jetsAtUEpsAndTransport N rfl htφ htℓ hrinit
  intro u hu
  have hp : (u,0) ∈ Q := ⟨hu,by constructor <;> linarith⟩
  obtain ⟨hr,hl,hφ⟩ := hjets u hu
  refine ⟨?_,?_,?_⟩
  · intro j hj
    exact (hr j hj).trans (normal_subset hsub hQ B.solution.2.1 j
      (B.solution.2.2.2.1.of_le (by exact_mod_cast hj)) hp)
  · intro j hj
    exact (hl j hj).trans (normal_subset hsub hQ B.solution.2.1 j
      ((B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hj)) hp)
  · intro j hj
    exact (hφ j hj).trans (normal_subset hsub hQ B.solution.2.1 j
      (B.solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) hp)

/-- Graph node P5IMP-DCONT, source difference data
(main-2026-12-04.tex L2177–2179): all scalar, radius and log-lapse
difference jets vanish on the bottom of the common epsilon rectangle.
Both original families of characteristic matching jets and their domain
restrictions are derived from the landed transport theorem. -/
theorem exteriorAuxiliaryFamily_differenceJets {k n : ℕ} {Λ κ C_H a T δ ε : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (hδ : 0 < δ) (hδε : δ < ε) (hεin : ε < -a) (hT : 0 < T) :
    let D := exteriorAux a ε T
    ∀ u ∈ Icc a (-ε),
      (∀ j ≤ k, ((partialV D)^[j] (fun p => F.scalar δ p-F.scalar ε p)) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] (fun p => F.radius δ p-F.radius ε p)) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] (fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p))) (u,0) = 0) := by
  dsimp only
  have hε : 0 < ε := hδ.trans hδε
  have hδin : δ < -a := hδε.trans hεin
  have hleft := exteriorAuxiliaryFamily_normalJets B F hδ hδin hT
  have hright := exteriorAuxiliaryFamily_normalJets B F hε hεin hT
  let D := exteriorAux a ε T
  let E := exteriorAux a δ T
  have hsub : D ⊆ E := fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hsδ := F.solution δ hδ hδin
  have hsε := F.solution ε hε hεin
  have hz (N : ℕ) (fδ fε fb : ℝ × ℝ → ℝ)
      (hcδ : ContDiffOn ℝ N fδ E) (hcε : ContDiffOn ℝ N fε D)
      (hmδ : ∀ u ∈ Icc a (-δ), ∀ j ≤ N,
        ((partialV E)^[j] fδ) (u,0) = ((partialV B.domain)^[j] fb) (u,0))
      (hmε : ∀ u ∈ Icc a (-ε), ∀ j ≤ N,
        ((partialV D)^[j] fε) (u,0) = ((partialV B.domain)^[j] fb) (u,0)) :
      ∀ u ∈ Icc a (-ε), ∀ j ≤ N,
        ((partialV D)^[j] (fun p => fδ p-fε p)) (u,0) = 0 := by
    intro u hu j hj
    have hp : (u,0) ∈ D := ⟨hu,le_rfl,hT.le⟩
    rw [Cm232.normal_sub hsε.2.1 j
      ((hcδ.mono hsub).of_le (by exact_mod_cast hj)) (hcε.of_le (by exact_mod_cast hj)) hp]
    dsimp only
    rw [normal_subset hsub hsε.2.1 hsδ.2.1 j (hcδ.of_le (by exact_mod_cast hj)) hp,
      hmδ u (hsub hp).1 j hj,hmε u hu j hj,sub_self]
  have hφ := hz k (F.scalar δ) (F.scalar ε) B.scalar hsδ.2.2.2.2.1 hsε.2.2.2.2.1
    (fun u hu => (hleft u hu).2.2) (fun u hu => (hright u hu).2.2)
  have hr := hz (k+1) (F.radius δ) (F.radius ε) B.radius hsδ.2.2.2.1 hsε.2.2.2.1
    (fun u hu => (hleft u hu).1) (fun u hu => (hright u hu).1)
  have hl := hz k (fun p => Real.log (F.lapse δ p)) (fun p => Real.log (F.lapse ε p))
    (fun p => Real.log (B.lapse p))
    (hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne'))
    (hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne'))
    (fun u hu => (hleft u hu).2.1) (fun u hu => (hright u hu).2.1)
  exact fun u hu => ⟨hφ u hu,hr u hu,hl u hu⟩

end CriticalCollapse.ExtOwnerC
