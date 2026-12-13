module

public import CriticalCollapse.Proofs.Upg277.ForwardModelFull
public import CriticalCollapse.Proofs.Upg277.ForwardCutoff
public import CriticalCollapse.Proofs.Upg277.ForwardAreaFull

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory
open scoped ENNReal

/-- Graph node C3-D1 (502;
,259–273): the full H4-AREA predecessor gives every
model-gauge regularity clause. The positive radius is the standing finite
cone radius; all interior cutoffs are quantified inside the conclusion.
The full predecessor is retained, including its unused Sobolev weights
and physical fourth-derivative bound. Constants may depend on epsilon. -/
theorem c3D1_of_inputs {n : ℕ} {V0 ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    (hR : 0 < forwardRadius rbg V0 ε) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    let J := Icc 0 R
    (hH4Area :
    ContDiffOn ℝ 3 d J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 d J) 0 (R) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j d J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (R)=0 →
      (∫ x in 0..R, iteratedDerivWithin j d J x*derivWithin ψ J x) =
        -(∫ x in 0..R, iteratedDerivWithin (j+1) d J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j d J r)^2*r) J) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (rbg (Elem.uEps ε,0)))) →
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ max K 0*(2*R)^(forwardHolderExponent n-α+1/2) ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
        (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
          MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
        (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
          (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
            -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x))) := by
  dsimp only
  intro hH4Area
  obtain ⟨hf,K,hK⟩ := CextO3.c3D1_of_area_input hR hH4Area.1 hH4Area.2.1
  obtain ⟨hα0,hα1,hY,hYbound⟩ := CextO2.classicalContinuation_dataClass
    (by positivity : 0 < 2*forwardRadius rbg V0 ε)
    (CextO.forwardHolderExponent_gt_half n) hf hK
  have hs : ∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v => forwardDatum n rbg φbg V0 ε (v/2)) (Icc 0 (2*ρ1)) := by
    intro ρ1 hρ1
    exact hH4Area.2.2.2.2.2.2.2.2.comp (by fun_prop)
      (fun v hv => ⟨by linarith only [hv.1],by linarith only [hv.2,hρ1.2]⟩)
  have hp (hn : n=4) := (Upg277.c3D1_model_sobolev_of_area_inputs hR hH4Area.1
    hH4Area.2.2.1 (hH4Area.2.2.2.2.2.2.1 hn)).2
  let R := forwardRadius rbg V0 ε
  let f := fun v => forwardDatum n rbg φbg V0 ε (v/2)
  let α := min (forwardHolderExponent n) (3/4)
  have hR2 : 0 < 2*R := by dsimp [R]; positivity
  have hLow := CextO2.thirdHolder_reduceExponent hR2
    (min_le_left (forwardHolderExponent n) (3/4)) hK
  have hBdd : BddAbove (holderSet α (2*R) (iteratedDerivWithin 3 f (Icc 0 (2*R)))) := by
    refine ⟨max K 0*(2*R)^(forwardHolderExponent n-α),?_⟩
    rintro q ⟨x,hx,y,hy,hxy,rfl⟩
    have hpos : 0 < |x-y|^α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    exact (div_le_iff₀ hpos).mpr (hLow x hx y hy)
  exact ⟨hf,K,hK,hs,hα0,hα1,hY,hYbound,
    (Centre.c3Classes_c3alpha_subset hR2 hf hBdd).2,hp⟩

end CriticalCollapse.C3Fwd
