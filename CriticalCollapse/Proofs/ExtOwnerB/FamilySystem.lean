module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyJets
public import CriticalCollapse.Proofs.Cm232.Difference

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Graph predecessor difference-system (source L2172–2193), instantiated
on the actual auxiliary family. The full four-clause conclusion, including
all normal jets and the actual commuted forcing, is derived internally. -/
theorem exteriorAuxiliaryFamily_differenceSystem
    {n k : ℕ} {Λ κ C_H a δ ε T : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (hδ : 0 < δ) (hδε : δ < ε) (hεin : ε < -a) (hT : 0 < T) :
    let D := exteriorAux a ε T
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let Δr := fun p => F.radius δ p-F.radius ε p
    let ΔΩ := fun p => F.lapse δ p-F.lapse ε p
    (∀ p, Φ p = (F.scalar δ) p - (F.scalar ε) p ∧ Δr p = (F.radius δ) p - (F.radius ε) p ∧ ΔΩ p = (F.lapse δ) p - (F.lapse ε) p) ∧
    (∀ u ∈ Icc a (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] Δr) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] ΔΩ) (u,0) = 0)) ∧
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar δ) (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * Cm232.mixedV (Icc a (-ε)) D (i+1) Φ p +
        partialU D (F.radius δ) p / (F.radius δ) p * ((partialV D)^[i+1] Φ) p +
        partialV D (F.radius δ) p / (F.radius δ) p * Cm232.mixedV (Icc a (-ε)) D i Φ p =
        ((partialV D)^[i] (Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε))) p -
          Cm232.waveCommutator (Icc a (-ε)) D (F.radius δ) Φ i p) := by
  dsimp only
  have hε : 0 < ε := hδ.trans hδε
  have hδin : δ < -a := hδε.trans hεin
  have ha : a < -ε := by linarith
  let D := exteriorAux a ε T
  let E := exteriorAux a δ T
  have hsε := F.solution ε hε hεin
  have hsδoriginal := F.solution δ hδ hδin
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsδoriginal hsub hsε.2.1
  have hjets := ExtOwnerC.exteriorAuxiliaryFamily_differenceJets B F hδ hδε hεin hT
  have hlogδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlogε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  refine ⟨fun p => ⟨rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro u hu
    refine ⟨(hjets u hu).1,(hjets u hu).2.1,?_⟩
    have he := Cm232.lapse_jets_of_log (uniqueDiffOn_Icc hT) hsε.2.1
      hsδ.2.2.1 hsε.2.2.1 hsδ.2.2.2.2.2.1 hsε.2.2.2.2.2.1 hu
      (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩) (by
        intro j hj
        have hh := (hjets u hu).2.2 j hj
        rw [Cm232.normal_sub hsε.2.1 j (hlogδ.of_le (by exact_mod_cast hj))
          (hlogε.of_le (by exact_mod_cast hj)) ⟨hu,le_rfl,hT.le⟩] at hh
        exact sub_eq_zero.mp hh)
    intro j hj
    rw [Cm232.normal_sub hsε.2.1 j (hsδ.2.2.1.of_le (by exact_mod_cast hj))
      (hsε.2.2.1.of_le (by exact_mod_cast hj)) ⟨hu,le_rfl,hT.le⟩]
    exact sub_eq_zero.mpr (he j hj)
  · intro V hV
    rw [F.outgoing_scalar ε hε hεin V hV]
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  · intro i hi p hp
    exact Cm232.difference_commuted ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr ha.le,-ε,right_mem_Icc.mpr ha.le,ha.ne⟩
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩ hsδ hsε
      (fun p hp => F.radius_pos δ hδ hδin p (hsub hp))
      (F.radius_pos ε hε hεin) hi hp

end CriticalCollapse.ExtOwnerB
