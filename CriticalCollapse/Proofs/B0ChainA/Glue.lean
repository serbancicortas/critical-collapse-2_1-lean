module

public import CriticalCollapse.Proofs.B0ChainA.GlueInduction
public import CriticalCollapse.Proofs.B0ChainA.GluePasting

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287

/-- Graph node B0-SOL#glue-across-C,
generic source-domain realization: C1-matched physical wave data determine
all jets and yield one smooth glued triple. The geometric inputs specify
the common curve and relative closedness of the two source sides. No
higher-jet matching or smoothness of the glued fields is assumed. -/
theorem b0Sol_smoothGlue_of_waveData {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {D1 D2 : Set (ℝ × ℝ)} {X1 X2 : Fin 3 → ℝ × ℝ → ℝ} {Λ : ℝ}
    {C slope : ℝ → ℝ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hX1 : ∀ i, Reg41Smooth D1 (X1 i)) (hX2 : ∀ i, Reg41Smooth D2 (X2 i))
    (hr1 : ∀ x ∈ D1, X1 2 x ≠ 0) (hr2 : ∀ x ∈ D2, X2 2 x ≠ 0)
    (hmap1 : MapsTo (fun u => (u,C u)) I D1)
    (hmap2 : MapsTo (fun u => (u,C u)) I D2)
    (hC : ∀ u ∈ I, HasDerivWithinAt C (slope u) I u)
    (hslope : ∀ u ∈ I, slope u ≠ 0)
    (hmatch : ∀ i, EqOn (fun u => X1 i (u,C u)) (fun u => X2 i (u,C u)) I ∧
      EqOn (fun u => partialU D1 (X1 i) (u,C u))
        (fun u => partialU D2 (X2 i) (u,C u)) I ∧
      EqOn (fun u => partialV D1 (X1 i) (u,C u))
        (fun u => partialV D2 (X2 i) (u,C u)) I)
    (hwave1 : EqOn (partialU D1 (partialV D1 (X1 0))) (reg41G D1 (X1 2) (X1 0)) D1 ∧
      EqOn (partialU D1 (partialV D1 (X1 1))) (reg41HL D1 Λ (X1 1) (X1 0)) D1 ∧
      EqOn (partialU D1 (partialV D1 (X1 2))) (reg41HR Λ (X1 1) (X1 2)) D1)
    (hwave2 : EqOn (partialU D2 (partialV D2 (X2 0))) (reg41G D2 (X2 2) (X2 0)) D2 ∧
      EqOn (partialU D2 (partialV D2 (X2 1))) (reg41HL D2 Λ (X2 1) (X2 0)) D2 ∧
      EqOn (partialU D2 (partialV D2 (X2 2))) (reg41HR Λ (X2 1) (X2 2)) D2)
    (hcommon : ∀ x ∈ D1, x ∈ D2 → ∃ u ∈ I, x = (u,C u))
    (hsep1 : ∀ x ∈ D1, x ∉ D2 → x ∉ closure D2)
    (hsep2 : ∀ x ∈ D2, x ∉ D1 → x ∉ closure D1) :
    ∃ X : Fin 3 → ℝ × ℝ → ℝ,
      (∀ i, EqOn (X i) (X1 i) D1 ∧ EqOn (X i) (X2 i) D2) ∧
      ∀ i, Reg41Smooth (D1 ∪ D2) (X i) := by
  classical
  let X : Fin 3 → ℝ × ℝ → ℝ := fun i => D1.piecewise (X1 i) (X2 i)
  have he1 : ∀ i, EqOn (X i) (X1 i) D1 := by
    intro i x hx
    exact piecewise_eq_of_mem D1 (X1 i) (X2 i) hx
  have he2 : ∀ i, EqOn (X i) (X2 i) D2 := by
    intro i x hx2
    by_cases hx1 : x ∈ D1
    · obtain ⟨u,hu,rfl⟩ := hcommon x hx1 hx2
      exact (he1 i hx1).trans ((hmatch i).1 hu)
    · exact piecewise_eq_of_notMem D1 (X1 i) (X2 i) hx1
  obtain ⟨_,hjets⟩ := b0Sol_allJets_of_waveData hI hd1 hd2 hX1 hX2 hr1 hr2
    hmap1 hmap2 hC hslope hmatch hwave1 hwave2
  refine ⟨X,fun i => ⟨he1 i,he2 i⟩,?_⟩
  intro i k
  apply glue_contDiffOn_union hd1.unique hd2.unique hsep1 hsep2 k
    ((hX1 i k).congr (he1 i)) ((hX2 i k).congr (he2 i))
  intro x hx1 hx2 j _
  rw [iteratedFDerivWithin_congr (he1 i) hx1 j, iteratedFDerivWithin_congr (he2 i) hx2 j]
  obtain ⟨u,hu,rfl⟩ := hcommon x hx1 hx2
  exact hjets i u hu j

end CriticalCollapse.B0ChainA
