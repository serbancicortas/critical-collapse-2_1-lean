module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull Gt36

/-- Identify the four radius profiles used by the Bondi comparison interface
with the spacetime operators on their parent carrier. The retained radius
interval may be strictly shorter than the outgoing side of the restriction. -/
theorem exteriorComparison_profile_operators {Λ u W : ℝ} {D E : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < partialV D r p) (hE : UniqueDiffOn ℝ E) (hED : E ⊆ D)
    (hW : 0 < W) (hSlice : MapsTo (fun v => (u,v)) (Icc 0 W) E) :
    let R := fun v => r (u,v)
    let J := Icc (R 0) (R W)
    let F := Function.invFunOn R (Icc 0 W)
    let γ := fun ρ => bondiGamma E Ω r (u,F ρ)
    let g := fun ρ => bondiGammabar E r (u,F ρ)
    let Φ := fun ρ => φ (u,F ρ)
    let N := fun ρ => partialU E φ (u,F ρ)
    ∀ v ∈ Icc 0 W,
      (∀ i ≤ 2, iteratedDerivWithin i γ J (R v) = ((BdBondi.radial D r)^[i] (lapseGamma D Ω r)) (u,v)) ∧
      (∀ i ≤ 2, iteratedDerivWithin i g J (R v) = ((BdBondi.radial D r)^[i] (lapseGammaBar D r)) (u,v)) ∧
      (∀ i ≤ 2, iteratedDerivWithin i Φ J (R v) = ((BdBondi.radial D r)^[i] φ) (u,v)) ∧
      (∀ i ≤ 1, iteratedDerivWithin i N J (R v) = ((BdBondi.radial D r)^[i] (partialU D φ)) (u,v)) := by
  intro R J F γ g Φ N
  have hr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hMap : MapsTo (fun v => (u,v)) (Icc 0 W) D := fun _ hv => hED (hSlice hv)
  have hR : ContDiffOn ℝ 4 R (Icc 0 W) := hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMap
  have hslope (v) (hv : v ∈ Icc 0 W) : 0 < derivWithin R (Icc 0 W) v := by
    change 0 < derivWithin (fun z => r (u,z)) _ _
    rw [(GammaCe.trace_hasDerivWithinAt hMap
      (hr.differentiableOn (by decide) _ (hMap hv))).derivWithin (uniqueDiffOn_Icc hW v hv)]
    exact hpos _ (hMap hv)
  obtain ⟨_,_,hInv,_,_,hF⟩ := P66ExtB.radialChart_interval hW hR hslope
  have jet {f fE : ℝ × ℝ → ℝ} {m : ℕ} (hm : m ≤ 4)
      (hf : ContDiffOn ℝ m f D) (hEq : EqOn fE f E)
      (hreg : ∀ j < m, DifferentiableOn ℝ ((BdBondi.radial D r)^[j] f) D) :
      ∀ i ≤ m, ∀ v ∈ Icc 0 W, iteratedDerivWithin i (fun ρ => fE (u,F ρ)) J (R v) =
        ((BdBondi.radial D r)^[i] f) (u,v) := by
    apply exteriorBondi_restrictedProfileJets hW hr hED hE hSlice (fun v hv => hpos _ (hMap hv))
      (fun _ _ => rfl) hEq hreg
    have h := (hf.comp (contDiffOn_const.prodMk contDiffOn_id) hMap).comp
      (hF.of_le (by exact_mod_cast hm)) hInv
    exact h.congr (fun ρ hρ => hEq (hSlice (hInv hρ)))
  have eγ : EqOn (bondiGamma E Ω r) (lapseGamma D Ω r) E := fun p hp => by
    change Ω p / partialV E r p = Ω p / partialV D r p
    rw [Model2.partialV_subset hED hE hp (hr.differentiableOn (by decide) p (hED hp))]
  have eg : EqOn (bondiGammabar E r) (lapseGammaBar D r) E := fun p hp => by
    change -2*partialU E r p = -2*partialU D r p
    rw [Model2.partialU_subset hED hE hp (hr.differentiableOn (by decide) p (hED hp))]
  have eN : EqOn (partialU E φ) (partialU D φ) E :=
    fun p hp => Model2.partialU_subset hED hE hp (hφ.differentiableOn (by decide) p (hED hp))
  have hγ : ContDiffOn ℝ 3 (lapseGamma D Ω r) D :=
    hs.2.2.1.div (contDiffOn_partialV hr hs.2.1) (fun p hp => (hpos p hp).ne')
  have hg : ContDiffOn ℝ 3 (lapseGammaBar D r) D := contDiffOn_const.mul (contDiffOn_partialU hr hs.2.1)
  have hN : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU hφ hs.2.1
  have jet2 {f fE : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (heq : EqOn fE f E) :=
    jet (m := 2) (by decide) (hf.of_le (by decide)) heq
      (fun i hi => exteriorBondi_regularity hs.2.1 hr hpos hf i (by omega))
  intro v hv
  refine ⟨fun i hi => jet2 hγ eγ i hi v hv,fun i hi => jet2 hg eg i hi v hv,
    fun i hi => jet2 hφ (fun _ _ => rfl) i hi v hv,?_⟩
  intro i hi
  apply jet (m := 1) (by decide) (hN.of_le (by decide)) eN _ i hi v hv
  intro j hj
  obtain rfl : j = 0 := by omega
  exact hN.differentiableOn (by decide)

end CriticalCollapse.Cond
