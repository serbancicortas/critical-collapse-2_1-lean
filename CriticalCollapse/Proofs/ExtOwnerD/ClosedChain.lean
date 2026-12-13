module

public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryAlgebra
public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryExponential
public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations
public import CriticalCollapse.Proofs.ExtOwnerD.H13
public import CriticalCollapse.Proofs.ExtOwnerD.UniformH13
public import CriticalCollapse.Proofs.ExtOwnerC.RowsOnLimit
public import CriticalCollapse.Proofs.ExtOwnerD.Assembly
public import CriticalCollapse.Proofs.ExtOwnerC.FullConvergence
public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.ExtOwnerB.AuxiliaryLanded
public import CriticalCollapse.Proofs.ExtOwnerC.CharacteristicCarrier
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyDevelopment
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyBootstrap
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceComplete
public import CriticalCollapse.Proofs.P51x289.Smallness
public import CriticalCollapse.Proofs.P51x289.Limit

@[expose] public section

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3-H13 (P51-E3-ROWS L218–230): the mixed
logarithmic lapse row for every actual classical auxiliary limit.
BASE is supplied by the landed source-limit theorem. The coefficient
calculation uses the scope-strict uniform H13 theorem internally. -/
theorem p51e3H13_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E K₁₃ : ℝ, 0 < U_E ∧ 0 < V_E ∧ 0 < K₁₃ ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U_E → 0 < T → T ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior a T) ΩE rE φE →
    localCkLimit k a T F.lapse ΩE →
    localCkLimit (k+1) a T F.radius rE →
    localCkLimit k a T F.scalar φE →
    ∀ p ∈ exterior a T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV (Ico a 0) (exterior a T) j (fun q => Real.log (ΩE q)) p| ≤
        K₁₃*|p.1|^((j:ℝ)*(Elem.b0c n^2+1)-1) := by
  obtain ⟨_CP,CB,_K9,_K4,U,V,_hCP,hCB,_hK9,_hK4,hU,_hU1,hV,_hV1,hrows⟩ :=
    ExtOwnerC.p51e3Rows_for_source_limit n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨K,hK,h13⟩ := p51e3H13_uniform_of_base k Λ CB hCB
  let Ur := min (1/2) ((4*CB)^(-(1/(Elem.b0c n^2+1))))
  have hUr : 0 < Ur := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨min U Ur,V,K,lt_min hU hUr,hV,hK,?_⟩
  intro a T ha haU hT hTV B F ΩE rE φE hs hΩ hr hφ
  have hb := (hrows a T ha (haU.trans (min_le_left _ _)) hT hTV B F ΩE rE φE hΩ hr hφ).1
  exact h13 n κ a T ha hT (haU.trans (min_le_right _ _)) ΩE rE φE hs hb

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3 (P51-E3-ROWS L51–81, L255–268): all thirteen
rows and the three classical top u-slice identities for every source
limit. All predecessor exports are supplied internally. The conclusion
contains precisely the graph clauses, with no additional continuity rows. -/
theorem p51e3_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    localCkLimit k uIn V₀ F.lapse Ω2 →
    localCkLimit (k+1) uIn V₀ F.radius r →
    localCkLimit k uIn V₀ F.scalar φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ p ∈ D,
      HasDerivWithinAt (fun u => ((partialV D)^[k] φ) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k] (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω2 φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k+1] r) (u,p.2))
        (((partialV D)^[k] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) := by
  obtain ⟨CP,CB,K9,K4,U,V,hCP,hCB,_hK9,_hK4,hU,_hU1,hV,_hV1,hsource⟩ :=
    ExtOwnerC.p51e3Rows_for_source_limit n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨UE,VE,C,hUE,hVE,hC,hUeq,_hVeq,hrows⟩ :=
    p51e3_of_inputs n k Λ κ C_H U V CP CB K9
      (CB*(C_H^2+V*(CB^2+|Λ| * CB/2))) K4 hCH hU hV (by linarith) hCB
  refine ⟨UE,VE,C,hUE,hVE,hC,?_⟩
  intro a T haU ha hT hTV B F Ω2 r φ hs hΩ hr hφ
  have haU' : |a| ≤ U := by
    rw [hUeq] at haU
    exact haU.trans (min_le_left _ _)
  have hTV' : T ≤ V := by
    have hve := _hVeq
    rw [hve] at hTV
    exact hTV.trans (min_le_left _ _)
  have hsource' := hsource a T ha haU' hT hTV' B F Ω2 r φ hΩ hr hφ
  have hall := hrows a T haU ha hT hTV Ω2 r φ hs hsource'.1
    hsource'.2.2.2.2.1 hsource'.2.2.2.1 hsource'.2.2.2.2.2
  exact ⟨hall.1,hall.2.1⟩

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#limit-satisfies-estimates
(main-2026-12-04 L2288): all thirteen limit rows, with every
P51E3 predecessor instantiated and no added continuity premise. -/
theorem mainPropositionExteriorRegion_limitSatisfiesEstimates_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    localCkLimit k uIn V₀ F.lapse Ω2 →
    localCkLimit (k+1) uIn V₀ F.radius r →
    localCkLimit k uIn V₀ F.scalar φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) := by
  obtain ⟨U,V,C,hU,hV,hC,hrows⟩ := p51e3_closed n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨U,V,C,hU,hV,hC,?_⟩
  intro a T haU ha hT hTV B F Ω2 r φ hs hΩ hr hφ
  exact (hrows a T haU ha hT hTV B F Ω2 r φ hs hΩ hr hφ).1

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#jet-matching-on-c0
(STATEMENTS-S5-S6 L150–153): value agreement and all three normal jet
families for every actual source limit. The complete landed CONV theorem
provides a matching limit; uniqueness transfers its jets to this one. -/
theorem mainPropositionExteriorRegion_jetMatchingOnC0_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    localCkLimit k a T F.lapse ΩE →
    localCkLimit (k+1) a T F.radius rE →
    localCkLimit k a T F.scalar φE →
    ∀ u ∈ Ico a 0,
      ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
      (∀ j ≤ k, ((partialV (exterior a T))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
      (∀ j ≤ k, ((partialV (exterior a T))^[j] (fun p => Real.log (ΩE p))) (u,0) =
        ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
      (∀ i ≤ k+1, ((partialV (exterior a T))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)) := by
  obtain ⟨χ,η₁,η₂,η₃,η₄,hχ,hη₃,hη₃₁,hη₁₂,hη₂₄,hη₄⟩ := P51x289.difference_exponents n
  obtain ⟨U,V,hU,_hU1,hV,_hV1,hconv⟩ :=
    ExtOwnerC.p53gConv_complete n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨U,V,hU,hV,?_⟩
  intro a T ha haU hT hTV B F ΩE rE φE hΩ hr hφ
  obtain ⟨Ωc,rc,φc,_hs,hΩc,hrc,hφc,_hlc,_hrpos,hmatch⟩ :=
    (hconv a T ha haU hT hTV B F).2.1
  have eΩ := localCkLimit_unique hΩ hΩc
  have er := localCkLimit_unique hr hrc
  have eφ := localCkLimit_unique hφ hφc
  have el : EqOn (fun p => Real.log (ΩE p)) (fun p => Real.log (Ωc p)) (exterior a T) :=
    fun p hp => congrArg Real.log (eΩ hp)
  intro u hu
  have hp : (u,0) ∈ exterior a T := ⟨hu,le_rfl,hT.le⟩
  obtain ⟨hΩ0,hr0,hφ0,hφj,hlj,hrj⟩ := hmatch u hu
  refine ⟨(eΩ hp).trans hΩ0,(er hp).trans hr0,(eφ hp).trans hφ0,?_,?_,?_⟩
  · intro j hj
    exact (Calc.iterate_partialV_congr j eφ hp).trans (hφj j hj)
  · intro j hj
    exact (Calc.iterate_partialV_congr j el hp).trans (hlj j hj)
  · intro j hj
    exact (Calc.iterate_partialV_congr j er hp).trans (hrj j hj)

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3-lambda0 (P51-E3-ROWS L77–81, L255–268):
the complete k=3 rows on the exterior, every pointwise restriction, and
every exponential epsilon cone, with one common constant. P51E3 is proved
internally. The fixed choice of kappa and C_H is supplied by B0-HYP51;
this theorem applies to each source-admissible instance. -/
theorem p51e3Lambda0_closed (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U_E V_E C : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (exterior uIn V₀) Ω2 r φ →
    localCkLimit 3 uIn V₀ F.lapse Ω2 →
    localCkLimit 4 uIn V₀ F.radius r →
    localCkLimit 3 uIn V₀ F.scalar φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let k : ℕ := 3
    let w := Elem.b0c n^2+1
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ u₁ ∈ Ico uIn 0, ∀ p ∈ exterior u₁ V₀,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ ε : ℝ, 0 < ε →
      let uε := -(2:ℝ)^(-(1/ε))
      uε ∈ Ioo uIn 0 → ∀ V ∈ Icc 0 V₀,
      let p : ℝ × ℝ := (uε,V)

      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) := by
  obtain ⟨U,V,C,hU,hV,hC,hrows⟩ := p51e3_closed n 3 hn (by omega) Λ κ C_H hΛ hκ hCH
  refine ⟨U,V,C,hU,hV,hC,?_⟩
  intro a T haU ha hT hTV B F Ω2 r φ hs hΩ hr hφ
  dsimp only
  have hh := (hrows a T haU ha hT hTV B F Ω2 r φ hs hΩ hr hφ).1
  refine ⟨hh,?_,?_⟩
  · intro u₁ hu₁ p hp
    exact hh p ⟨⟨hu₁.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  · intro ε _hε huε V hV
    exact hh (-(2:ℝ)^(-(1/ε)),V) ⟨⟨huε.1.le,huε.2⟩,hV⟩

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289 P5a288

/-- Proposition 5.1 auxiliary-family construction (main-2026-12-04
L1948–1967): the landed auxiliary owner constructs every epsilon member
on its full rectangle. Compact past collars are chosen separately for
each member; no fixed-width background collar or family is assumed. -/
theorem exteriorAuxiliaryFamily_exists
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
      Nonempty (ExteriorAuxiliaryFamily B T) := by
  classical
  let H := C_H*(1+κ/2)
  have hCHp : 0 < C_H := by linarith
  have hH : C_H ≤ H := by dsimp [H]; nlinarith only [hCHp,hκ]
  have hHκ : C_H*(κ/2) ≤ H := by dsimp [H]; nlinarith only [hCHp]
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨_Cw,_Clow,_Cdu,_Ctop,_Clapse,_Cr,_CPA,U,V,
      _hCw,_hClow,_hCdu,_hCtop,_hClapse,_hCr,_hCPA,hU,_hU1,hV,_hV1,haux⟩ :=
    ExtOwnerB.mainPropositionAuxiliaryExteriorRegion n k hn hk Λ κ H _ _
      hΛ hκ (hCH.trans hH) hδ₁ hδ₁₂ hδ₂
  refine ⟨U,V,hU,hV,?_⟩
  intro a T ha haU hT hTV B
  have hmember : ∀ ε : ℝ, 0 < ε → ε < -a →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution k Λ (exteriorAux a ε T) Ω r φ ∧
        (∀ p ∈ exteriorAux a ε T, 0 < r p) ∧
        (∀ u ∈ Icc a (-ε), Ω (u,0) = B.lapse (u,0) ∧
          r (u,0) = B.radius (u,0) ∧ φ (u,0) = B.scalar (u,0)) ∧
        (∀ V ∈ Icc 0 T, φ (-ε,V) = ∑ j ∈ Finset.range (k+1),
          V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] B.scalar) (-ε,0)) ∧
        (∀ V ∈ Icc 0 T, Real.log (Ω (-ε,V)) = ∑ j ∈ Finset.range (k+1),
          V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (-ε,0)) ∧
        (∀ V ∈ Icc 0 T,
          partialV (exteriorAux a ε T) (partialV (exteriorAux a ε T) r) (-ε,V) =
            partialV (exteriorAux a ε T) (fun p => Real.log (Ω p)) (-ε,V)*
              partialV (exteriorAux a ε T) r (-ε,V) -
            r (-ε,V)*(partialV (exteriorAux a ε T) φ (-ε,V))^2) ∧
        partialV (exteriorAux a ε T) r (-ε,0) = partialV B.domain B.radius (-ε,0) := by
    intro ε hε hεa
    have hae : a < -ε := by linarith
    obtain ⟨S,hS,hsub⟩ := B.collar (-ε) ⟨hae.le,by linarith⟩
    obtain ⟨b,hbΩ,hbr,hbφ⟩ := ExtOwnerC.exteriorBackground_characteristicData
      B hε hεa hS hsub hCHp hH hHκ
    have hex := haux a ε T S hε hεa haU hT hTV hS b
    rw [hbΩ,hbr,hbφ] at hex
    obtain ⟨y,m,hm⟩ := hex
    rcases hm with ⟨hy,hy0,hy1,hfull,hs,_⟩
    have hD : m.domain = exteriorAux a ε T := subset_antisymm m.sub hfull
    obtain ⟨hin,hout⟩ := Data223.auxiliaryDatum_traces (k := k) (S := S)
      (Ω2 := B.lapse) (φ := B.scalar) hy0
    have hj (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (j : ℕ) (hjk : j ≤ k) :=
      ExtOwnerC.exteriorBackground_jet_on_collar B hε hεa hS hsub hf j hjk
    have hTaylor (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (V : ℝ) :
        Ode.taylorPoly k (Data223.backgroundJet S ε f) V =
          ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] f) (-ε,0) := by
      unfold Ode.taylorPoly
      apply Finset.sum_congr rfl
      intro j hjmem
      rw [hj f hf j (by have := Finset.mem_range.mp hjmem; omega)]
      ring
    have hleft (V : ℝ) (hV : V ∈ Icc 0 T) : (-ε,V) ∈ Geom.dataR a (-ε) 0 T :=
      Or.inl ⟨rfl,hV⟩
    have hright (u : ℝ) (hu : u ∈ Icc a (-ε)) : (u,0) ∈ Geom.dataR a (-ε) 0 T :=
      Or.inr ⟨hu,rfl⟩
    have hradius (V : ℝ) (hV : V ∈ Icc 0 T) : m.radius (-ε,V) = y V := by
      have hh := m.data.2.1 (hleft V hV)
      dsimp only at hh
      rw [hout V] at hh
      exact hh
    refine ⟨m.lapse,m.radius,m.scalar,hs,?_,?_,?_,?_,?_,?_⟩
    · intro p hp
      exact m.positive p (hD.symm ▸ hp) (by simp)
    · intro u hu
      have hΩ := m.data.1 (hright u hu)
      have hr := m.data.2.1 (hright u hu)
      have hφ := m.data.2.2 (hright u hu)
      dsimp only at hΩ hr hφ
      rw [hin u] at hΩ hr hφ
      change m.lapse (u,0) = Real.exp (Real.log (B.lapse (u,0))) at hΩ
      rw [Real.exp_log (B.solution.2.2.2.2.2.1 _ (B.cone u ⟨hu.1,by linarith [hu.2]⟩))] at hΩ
      exact ⟨hΩ,hr,hφ⟩
    · intro V hV
      have hh := m.data.2.2 (hleft V hV)
      dsimp only at hh
      rw [hout V] at hh
      change m.scalar (-ε,V) = Ode.taylorPoly k _ V at hh
      exact hh.trans (hTaylor _ B.solution.2.2.2.2.1 V)
    · intro V hV
      have hh := m.data.1 (hleft V hV)
      dsimp only at hh
      rw [hout V] at hh
      change m.lapse (-ε,V) = Real.exp (Ode.taylorPoly k _ V) at hh
      rw [hh,Real.log_exp]
      exact hTaylor _ (B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')) V
    · intro V hV
      exact Bnc04b.auxiliaryRadius_constraint hs ⟨⟨hae.le,le_rfl⟩,hV⟩
    · have he := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hs.2.1
        (show -ε ∈ Icc a (-ε) from ⟨hae.le,le_rfl⟩) 1
        (hs.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))) 0 ⟨le_rfl,hT.le⟩
      simp only [Function.iterate_one,iteratedDerivWithin_one] at he
      change partialV (Icc a (-ε) ×ˢ Icc 0 T) m.radius (-ε,0) = _
      rw [he]
      change derivWithin (fun V => m.radius (-ε,V)) (Icc 0 T) 0 = _
      rw [derivWithin_congr hradius (hradius 0 ⟨le_rfl,hT.le⟩),hy1]
      exact ExtOwnerC.exteriorBackground_jet_on_collar B hε hεa hS hsub
        (B.solution.2.2.2.1.of_le (by exact_mod_cast (Nat.le_succ k))) 1 (by omega)
  choose Ω r φ hm using hmember
  let Ωf := fun ε p => if h : 0 < ε ∧ ε < -a then Ω ε h.1 h.2 p else 0
  let rf := fun ε p => if h : 0 < ε ∧ ε < -a then r ε h.1 h.2 p else 0
  let φf := fun ε p => if h : 0 < ε ∧ ε < -a then φ ε h.1 h.2 p else 0
  refine ⟨{ lapse := Ωf
            radius := rf
            scalar := φf
            solution := ?_
            radius_pos := ?_
            incoming := ?_
            outgoing_scalar := ?_
            outgoing_lapse := ?_
            outgoing_radius := ?_
            radius_initial_jet := ?_ }⟩
  all_goals
    intro ε hε hεa
    simp only [Ωf,rf,φf,dite_eq_left (show 0 < ε ∧ ε < -a from ⟨hε,hεa⟩)]
  · exact (hm ε hε hεa).1
  · exact (hm ε hε hεa).2.1
  · exact (hm ε hε hεa).2.2.1
  · exact (hm ε hε hεa).2.2.2.1
  · exact (hm ε hε hεa).2.2.2.2.1
  · exact (hm ε hε hεa).2.2.2.2.2.1
  · exact (hm ε hε hεa).2.2.2.2.2.2

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289 P5a288

/-- Graph node P:main-proposition-exterior-region#smallness-choice
(main-2026-12-04 L1845,L2256; P51-E3-ROWS Corr-9): one pair of
independent thresholds supplies the complete auxiliary and difference
bootstrap conclusions and strict relative H7 smallness. Every analytic
predecessor is supplied internally. Exponents depend only on n. -/
theorem mainPropositionExteriorRegion_smallnessChoice_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    let δ₁ := 1+Elem.b0c n^2/3
    let δ₂ := 1+2*Elem.b0c n^2/3
    let χ := w/12
    let η₁ := w/6
    let η₂ := w/3
    let η₃ := w/12
    let η₄ := w/2
    ∃ Cw C_PRE C_d C U V : ℝ,
    0 < Cw ∧ 1 ≤ C_PRE ∧ 0 < C_d ∧ 1 ≤ C ∧ 0 < U ∧ 0 < V ∧
    U ≤ min (1/2) ((4*C)^(-(1/w))) ∧ χ+η₁ ≤ δ₁ ∧
    (2*C/κ)*U^(2-Elem.b0alpha n) < 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    (∀ ε : ℝ, 0 < ε → ε < -a →
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
    D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) ∧
    (∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -a →
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let L := fun p => F.lapse δ p-F.lapse ε p
    let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] FF) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))) ∧
    (∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior a T) Ω2 r φ →
      localCkLimit k a T F.lapse Ω2 →
      localCkLimit (k+1) a T F.radius r →
      localCkLimit k a T F.scalar φ →
      (∀ p ∈ exterior a T, 0 < partialV (exterior a T) r p) ∧
        ¬ HasTrappedCircle (exterior a T) r) := by
  dsimp only
  let w := Elem.b0c n^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨Cw,hCw,haux⟩ := ExtOwnerC.exteriorAuxiliaryFamily_bootstrapClosure n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨UA,VA,hUA,_hUA1,hVA,_hVA1,haux⟩ := haux _ _ hδ₁ hδ₁₂ hδ₂
  obtain ⟨CP,CD,UD,VD,hCP,hCD,hUD,_hUD1,hVD,_hVD1,hdiff⟩ :=
    ExtOwnerC.exteriorDifference_bootstrap n k hn hk Λ κ C_H
      (w/12) (w/6) (w/3) (w/12) (w/2) hΛ hκ hCH
      (by positivity) (by positivity) (by linarith) (by linarith) (by linarith) (by dsimp [w] at *; linarith)
  obtain ⟨UE,VE,C,hUE,hVE,hC,hrows⟩ := p51e3_closed n k hn hk Λ κ C_H hΛ hκ hCH
  let Ur := min (1/2) ((4*C)^(-(1/w)))
  have hUr : 0 < Ur := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨U,V,hU,hV,hUA',hVA',hUD',hVD',hUE',hVE',hsmall⟩ :=
    P51x289.mainPropositionExteriorRegion_smallnessChoice_of_thresholds n hn κ C
      UA VA UD VD (min UE Ur) VE hκ (by linarith) hUA hVA hUD hVD (lt_min hUE hUr) hVE
  refine ⟨Cw,CP,CD,C,U,V,hCw,hCP,hCD,hC,hU,hV,
    hUE'.trans (min_le_right _ _),?_,hsmall,?_⟩
  · nlinarith only [sq_nonneg (Elem.b0c n)]
  intro a T ha haU hT hTV B F
  refine ⟨?_,?_,?_⟩
  · intro ε hε hεa
    exact haux a ε T hε hεa (haU.trans hUA') hT (hTV.trans hVA') B F
  · intro δ ε hδ hδε hεa
    exact hdiff a δ ε T hδ hδε hεa (haU.trans hUD') hT (hTV.trans hVD') B F
  · intro Ω2 r φ hs hΩ hr hφ
    have hest := (hrows a T (haU.trans (hUE'.trans (min_le_left _ _))) ha hT
      (hTV.trans hVE') B F Ω2 r φ hs hΩ hr hφ).1
    have hsmallA : (2*C/κ)*|a|^(2-Elem.b0alpha n) < 1 :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg a) haU (Elem.b0Par_two_sub_alpha n hn).2.1.le)
        (by positivity)).trans_lt hsmall
    exact P51x289.mainPropositionExteriorRegion_noTrappedSurfaces_of_inputs
      n k hn κ C hκ hC a T Ω2 r φ hsmallA hest

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Quantitative portion of graph node
P:main-proposition-exterior-region#no-trapped-surfaces
(main-2026-12-04 L1849,L2288): uniform positivity and absence of trapped
circles for every source limit. The complete limit estimates and the
relative H7 smallness are derived internally. The full-spacetime locally
nakedness clause requires a separate geometric argument. -/
theorem mainPropositionExteriorRegion_noTrappedSurfaces_closed
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior a T) Ω2 r φ →
    localCkLimit k a T F.lapse Ω2 →
    localCkLimit (k+1) a T F.radius r →
    localCkLimit k a T F.scalar φ →
      (∀ p ∈ exterior a T, 0 < partialV (exterior a T) r p) ∧
        ¬ HasTrappedCircle (exterior a T) r := by
  obtain ⟨_Cw,_CP,_CD,_C,U,V,_hCw,_hCP,_hCD,_hC,hU,hV,_hUr,_hχ,_hsmall,hall⟩ :=
    mainPropositionExteriorRegion_smallnessChoice_closed n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨U,V,hU,hV,?_⟩
  intro a T ha haU hT hTV B F
  exact (hall a T ha haU hT hTV B F).2.2

end CriticalCollapse.ExtOwnerD

namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Quantitative E1–E4 portion of graph node
P:main-proposition-exterior-region (main-2026-12-04 L1836–1850):
construct the family and its classical limit, match every normal jet,
prove all thirteen estimates and the three top slice identities, and
exclude trapped circles. Every analytic predecessor is supplied inside
the proof. The geometric full-spacetime clause requires its interior
assembly. -/
theorem mainPropositionExteriorRegion_analytic
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ U V C : ℝ, 0 < U ∧ 0 < V ∧ 0 < C ∧
      ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ V →
      ∀ B : ExteriorBackground k n Λ κ C_H uIn,
      ∃ ΩE rE φE : ℝ × ℝ → ℝ,
      let D := exterior uIn V₀
      let I := Ico uIn 0
      IsDoubleNullSolution k Λ D ΩE rE φE ∧
      (∀ u ∈ Ico uIn 0,
      ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
      (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
      (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
        ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
      (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0))) ∧
      (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φE p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |rE p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i rE p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C*|p.1|^(w-1)) ∧
      |partialU D ΩE p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (ΩE q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
      (∀ p ∈ D,
      HasDerivWithinAt (fun u => ((partialV D)^[k] φE) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08PhiSource D rE φE)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k] (fun q => Real.log (ΩE q))) (u,p.2))
        (((partialV D)^[k-1] (Ode4.bn08LogSource Λ D ΩE φE)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV D)^[k+1] rE) (u,p.2))
        (((partialV D)^[k] (Ode4.bn08RadiusSource Λ ΩE rE)) p) I p.1) ∧
      (∀ p ∈ D, 0 < partialV D rE p) ∧ ¬ HasTrappedCircle D rE := by
  dsimp only
  obtain ⟨UA,VA,hUA,hVA,hfamily⟩ := exteriorAuxiliaryFamily_exists n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨UE,VE,C,hUE,hVE,hC,hrows⟩ := p51e3_closed n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨UJ,VJ,hUJ,hVJ,hjets⟩ := mainPropositionExteriorRegion_jetMatchingOnC0_closed n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨χ,η₁,η₂,η₃,η₄,hχ,hη₃,hη₃₁,hη₁₂,hη₂₄,hη₄⟩ := difference_exponents n
  obtain ⟨UC,VC,hUC,_hUC1,hVC,_hVC1,hconv⟩ :=
    ExtOwnerC.mainPropositionExteriorRegion_convergenceAndLimitSolution_closed
      n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄ hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨U,V,hU,hV,hUA',hVA',hUC',hVC',hUE',hVE',hsmall⟩ :=
    P51x289.mainPropositionExteriorRegion_smallnessChoice_of_thresholds n hn κ C
      UA VA (min UC UJ) (min VC VJ) UE VE hκ (by linarith)
      hUA hVA (lt_min hUC hUJ) (lt_min hVC hVJ) hUE hVE
  refine ⟨U,V,C,hU,hV,by linarith,?_⟩
  intro a T haU ha hT hTV B
  obtain ⟨F⟩ := hfamily a T ha (haU.trans hUA') hT (hTV.trans hVA') B
  obtain ⟨ΩE,rE,φE,hs,hΩ,hr,hφ,_hl,_hrates,_hmatch⟩ :=
    hconv a T ha (haU.trans (hUC'.trans (min_le_left _ _))) hT
      (hTV.trans (hVC'.trans (min_le_left _ _))) B F
  have he := hrows a T (haU.trans hUE') ha hT (hTV.trans hVE') B F ΩE rE φE hs hΩ hr hφ
  have hj := hjets a T ha (haU.trans (hUC'.trans (min_le_right _ _))) hT
    (hTV.trans (hVC'.trans (min_le_right _ _))) B F ΩE rE φE hΩ hr hφ
  have hsmallA : (2*C/κ)*|a|^(2-Elem.b0alpha n) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg a) haU (Elem.b0Par_two_sub_alpha n hn).2.1.le)
      (by positivity)).trans_lt hsmall
  have hnt := P51x289.mainPropositionExteriorRegion_noTrappedSurfaces_of_inputs
    n k hn κ C hκ hC a T ΩE rE φE hsmallA he.1
  exact ⟨ΩE,rE,φE,hs,hj,he.1,he.2,hnt.1,hnt.2⟩

end CriticalCollapse.ExtOwnerD
