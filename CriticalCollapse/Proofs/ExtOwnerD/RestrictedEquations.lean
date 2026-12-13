module

public import CriticalCollapse.Proofs.ExtOwnerC.WaveJetBound
public import CriticalCollapse.Proofs.P51x289.Mix
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph nodes P52P-MIX and P52P-JET:
the three restricted equations, including the top u-slice derivatives,
follow from the frozen classical solution equations. All Leibniz factors
are the actual normal jets and classical mixed jets. -/
theorem restricted_mixed_hierarchy {k : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let D := I ×ˢ J
    let jet := fun f i => ((partialV D)^[i] f) p
    let mix := fun f i => Cm232.mixedV I D i f p
    (∀ i ≤ k, mix r (i+1) =
      (Λ/2)*Bnc04b.auxiliaryJetProduct i (jet Ω2) (jet r)) ∧
    (∀ i, i+1 ≤ k →
      2*Bnc04b.auxiliaryJetProduct i (jet r) (fun j => mix φ (j+1)) =
        -Bnc04b.auxiliaryJetProduct i (mix r) (fun j => jet φ (j+1)) -
          Bnc04b.auxiliaryJetProduct i (fun j => jet r (j+1)) (mix φ)) ∧
    (∀ i, i+1 ≤ k → mix (fun q => Real.log (Ω2 q)) (i+1) =
      -Bnc04b.auxiliaryJetProduct i (mix φ) (fun j => jet φ (j+1)) +
        (Λ/2)*jet Ω2 i) := by
  let D := I ×ˢ J
  let jet := fun f i => ((partialV D)^[i] f) p
  let mix := fun f i => Cm232.mixedV I D i f p
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hcl := Cm232.product_subset_closure_interior hI hJ hIn hJn
  have hM := P51x289.p51e3Mix hI hJ hIn hJn hs hrpos
  have hU {l m : ℕ} {f : ℝ × ℝ → ℝ} (hm : m+1 ≤ l)
      (hf : ContDiffOn ℝ l f D) : jet (partialU D f) m = mix f m := by
    dsimp only [jet,mix]
    rw [Calc.iterate_partialV_partialU_comm hs.2.1 hcl m
      (hf.of_le (by exact_mod_cast hm)) hp]
    exact (Cm232.mixedV_eq_partialU hIU hs.2.1
      (hf.of_le (by exact_mod_cast hm)) hp).symm
  have hφSource (i : ℕ) (hi : i+1 ≤ k) :
      jet (Ode4.bn08PhiSource D r φ) i = mix φ (i+1) := by
    exact ((hM.1 (i+1) (by omega) hi p hp).1.derivWithin (hIU p.1 hp.1)).symm
  have hωSource (i : ℕ) (hi : i+1 ≤ k) :
      jet (Ode4.bn08LogSource Λ D Ω2 φ) i = mix (fun q => Real.log (Ω2 q)) (i+1) := by
    exact ((hM.1 (i+1) (by omega) hi p hp).2.derivWithin (hIU p.1 hp.1)).symm
  change (∀ i ≤ k, mix r (i+1) = _) ∧ (∀ i, i+1 ≤ k → _) ∧ (∀ i, i+1 ≤ k → _)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he := (hM.2.1 (i+1) (by omega) (by omega) p hp).derivWithin (hIU p.1 hp.1)
    change mix r (i+1) = jet (Ode4.bn08RadiusSource Λ Ω2 r) i at he
    rw [he]
    have hΩ : ContDiffOn ℝ i Ω2 D := hs.2.2.1.of_le (by exact_mod_cast hi)
    have hr : ContDiffOn ℝ i r D := hs.2.2.2.1.of_le (by norm_cast; omega)
    have heq : EqOn (Ode4.bn08RadiusSource Λ Ω2 r) (fun q => (Λ/2)*(Ω2 q*r q)) D := by
      intro q hq
      dsimp [Ode4.bn08RadiusSource]
      ring
    dsimp only [jet]
    rw [Calc.iterate_partialV_congr i heq hp,
      Bnc04b.auxiliaryNormal_const_mul hs.2.1 i (Λ/2) (hΩ.mul hr) p hp,
      Bnc04b.auxiliaryNormal_product hJ hJn hs.2.1 hΩ hr hp]
  · intro i hi
    have he := Bnc04b.auxiliaryNormal_scalar_hierarchy hJ hJn hs hrpos hi hp
    dsimp only at he
    change 2*Bnc04b.auxiliaryJetProduct i (jet r) (jet (Ode4.bn08PhiSource D r φ)) =
      -Bnc04b.auxiliaryJetProduct i (jet (partialU D r)) (jet (partialV D φ)) -
        Bnc04b.auxiliaryJetProduct i (jet (partialV D r)) (jet (partialU D φ)) at he
    have hleft : Bnc04b.auxiliaryJetProduct i (jet r) (jet (Ode4.bn08PhiSource D r φ)) =
        Bnc04b.auxiliaryJetProduct i (jet r) (fun j => mix φ (j+1)) := by
      apply Bnc04b.auxiliaryJetProduct_congr (fun j hj => rfl)
      intro j hj
      exact hφSource j (by omega)
    have hright1 : Bnc04b.auxiliaryJetProduct i (jet (partialU D r)) (jet (partialV D φ)) =
        Bnc04b.auxiliaryJetProduct i (mix r) (fun j => jet φ (j+1)) := by
      apply Bnc04b.auxiliaryJetProduct_congr
      · intro j hj; exact hU (by omega : j+1 ≤ k+1) hs.2.2.2.1
      · intro j hj; simp only [jet,Function.iterate_succ_apply]
    have hright2 : Bnc04b.auxiliaryJetProduct i (jet (partialV D r)) (jet (partialU D φ)) =
        Bnc04b.auxiliaryJetProduct i (fun j => jet r (j+1)) (mix φ) := by
      apply Bnc04b.auxiliaryJetProduct_congr
      · intro j hj; simp only [jet,Function.iterate_succ_apply]
      · intro j hj; exact hU (by omega : j+1 ≤ k) hs.2.2.2.2.1
    rw [hleft,hright1,hright2] at he
    exact he
  · intro i hi
    have he := Bnc04b.auxiliaryNormal_log_hierarchy hJ hJn hs hi hp
    dsimp only at he
    change jet (Ode4.bn08LogSource Λ D Ω2 φ) i =
      -Bnc04b.auxiliaryJetProduct i (jet (partialU D φ)) (jet (partialV D φ))+(Λ/2)*jet Ω2 i at he
    have hprod : Bnc04b.auxiliaryJetProduct i (jet (partialU D φ)) (jet (partialV D φ)) =
        Bnc04b.auxiliaryJetProduct i (mix φ) (fun j => jet φ (j+1)) := by
      apply Bnc04b.auxiliaryJetProduct_congr
      · intro j hj; exact hU (by omega : j+1 ≤ k) hs.2.2.2.2.1
      · intro j hj; simp only [jet,Function.iterate_succ_apply]
    rw [hωSource i hi,hprod] at he
    exact he

end CriticalCollapse.ExtOwnerD
