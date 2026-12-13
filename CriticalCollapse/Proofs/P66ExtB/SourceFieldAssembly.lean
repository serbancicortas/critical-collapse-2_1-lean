module

public import CriticalCollapse.Proofs.ExtOwnerD.ClosedChain
public import CriticalCollapse.Proofs.GarfProv.Bridge

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set P51x289

/-- P66-JAC source-field adapter (P66-BOOTSTRAP L389-405): paste the
actual auxiliary limit to its original background. The landed full seam
matching export supplies every value and jet identification; none is a
hypothesis on free fields. The ambient representative agrees with each
source field on that field's original domain. -/
theorem sourceFields_from_landed_matching (n : ℕ) (hn : 4 ≤ n)
    (Λ κ C_H : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∀ B : ExteriorBackground 3 n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (exterior a T) ΩE rE φE →
    localCkLimit 3 a T F.lapse ΩE →
    localCkLimit 4 a T F.radius rE →
    localCkLimit 3 a T F.scalar φE →
    let Ω := fun p : ℝ × ℝ => if p.2 ≤ 0 then B.lapse p else ΩE p
    let r := fun p : ℝ × ℝ => if p.2 ≤ 0 then B.radius p else rE p
    let φ := fun p : ℝ × ℝ => if p.2 ≤ 0 then B.scalar p else φE p
    EqOn Ω ΩE (exterior a T) ∧ EqOn r rE (exterior a T) ∧
    EqOn φ φE (exterior a T) ∧
    EqOn Ω B.lapse B.domain ∧ EqOn r B.radius B.domain ∧
    EqOn φ B.scalar B.domain ∧
    IsDoubleNullSolution 3 Λ (exterior a T) Ω r φ ∧
    IsDoubleNullSolution 3 Λ B.domain Ω r φ ∧
    (∀ u ∈ Ico a 0,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV (exterior a T))^[j] φ) (u,0) =
        ((partialV B.domain)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV (exterior a T))^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV B.domain)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV (exterior a T))^[j] r) (u,0) =
        ((partialV B.domain)^[j] r) (u,0))) := by
  obtain ⟨U,V,hU,hV,hMatching⟩ :=
    ExtOwnerD.mainPropositionExteriorRegion_jetMatchingOnC0_closed
      n 3 hn (by omega) Λ κ C_H hΛ hκ hCH
  refine ⟨U,V,hU,hV,?_⟩
  intro a T ha haU hT hTV B F ΩE rE φE hs hΩ hr hφ
  dsimp only
  have hm := hMatching a T ha haU hT hTV B F ΩE rE φE hΩ hr hφ
  have posEq (f g : ℝ × ℝ → ℝ)
      (h : ∀ u ∈ Ico a 0, f (u,0) = g (u,0)) :
      EqOn (fun p => if p.2 ≤ 0 then g p else f p) f (exterior a T) := by
    intro p hp
    by_cases hv : p.2 ≤ 0
    · have hz : p.2 = 0 := le_antisymm hv hp.2.1
      change (if p.2 ≤ 0 then g p else f p) = f p
      rw [ite_eq_left hv]
      have hp0 : p = (p.1,0) := Prod.ext rfl hz
      exact (congrArg g hp0).trans ((h p.1 hp.1).symm.trans (congrArg f hp0.symm))
    · simp only [hv,ite_false]
  have negEq (f g : ℝ × ℝ → ℝ) :
      EqOn (fun p => if p.2 ≤ 0 then g p else f p) g B.domain := by
    intro p hp
    exact ite_eq_left (B.past hp)
  have eΩ := posEq ΩE B.lapse (fun u hu => (hm u hu).1)
  have er := posEq rE B.radius (fun u hu => (hm u hu).2.1)
  have eφ := posEq φE B.scalar (fun u hu => (hm u hu).2.2.1)
  have nΩ := negEq ΩE B.lapse
  have nr := negEq rE B.radius
  have nφ := negEq φE B.scalar
  refine ⟨eΩ,er,eφ,nΩ,nr,nφ,GarfProv.solution_congr eΩ er eφ hs,
    GarfProv.solution_congr nΩ nr nφ B.solution,?_⟩
  intro u hu
  have hp : (u,0) ∈ exterior a T := ⟨hu,le_rfl,hT.le⟩
  have hn0 := B.cone u hu
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · intro j hj
    exact (Calc.iterate_partialV_congr j eφ hp).trans
      (((hm u hu).2.2.2.1 j hj).trans (Calc.iterate_partialV_congr j nφ hn0).symm)
  · intro j hj
    exact (Calc.iterate_partialV_congr j (fun p hp => congrArg Real.log (eΩ hp)) hp).trans
      (((hm u hu).2.2.2.2.1 j hj).trans
        (Calc.iterate_partialV_congr j (fun p hp => congrArg Real.log (nΩ hp)) hn0).symm)
  · intro j hj
    exact (Calc.iterate_partialV_congr j er hp).trans
      (((hm u hu).2.2.2.2.2 j hj).trans (Calc.iterate_partialV_congr j nr hn0).symm)

/-- P51E3 source-limit convention (P52-GAPS L245-273): changing the
ambient representative off the actual exterior preserves the entire
local classical Ck convergence relation. -/
theorem sourceLimit_congr {m : ℕ} {a T : ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (he : EqOn g f (exterior a T)) (hf : localCkLimit m a T F f) :
    localCkLimit m a T F g := by
  intro ε₀ hε₀ hε₀a j hj
  have hsub : exteriorAux a ε₀ T ⊆ exterior a T :=
    fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt (neg_neg_of_pos hε₀)⟩,hp.2⟩
  exact (hf ε₀ hε₀ hε₀a j hj).congr_right
    (fun p hp => (iteratedFDerivWithin_congr (he.mono hsub) hp j).symm)

end CriticalCollapse.P66ExtB
