module

public import CriticalCollapse.Proofs.C3Fwd.AreaFamilyOnBackground
public import CriticalCollapse.Proofs.C3Fwd.ExactC3

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem CextO YClass

/-- Graph node C3-D1 (C3-FUTURE-CENTRE L450–452,502). The complete
area-radius result on the selected background supplies the source
Hölder, smoothness, Y3 and fourth Sobolev data in the model gauge. -/
theorem c3D1_on_landed_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
    let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
    ∀ εfam ε : ℝ, ε ∈ Ioo 0 (min εfam (1/Real.logb 2 (1/UF))) →
      uEps ε ∈ Ioo uIn 0 →
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f) := by
  dsimp only
  obtain ⟨U,Vstar,hU,hVstar,hArea⟩ := h4Area_on_landed_background n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVmax
  obtain ⟨Ωbg,rbg,φbg,hSol,hData⟩ := hArea uIn V0 hu huIn hV0 hVmax
  refine ⟨Ωbg,rbg,φbg,hSol,?_⟩
  intro εfam ε hε huε
  obtain ⟨hR,hH4,_,hHolder,_,hSmooth,hLp⟩ := hData ε hε.1 ⟨huε.1.le,huε.2⟩
  exact c3D1_transport_classes hR hHolder.1 hHolder.2 hH4.1 hLp hSmooth

end CriticalCollapse.C3Fwd
