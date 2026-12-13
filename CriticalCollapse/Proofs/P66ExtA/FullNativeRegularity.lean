module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorRenormalizedTrace
public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set DoubleNull Geom LocRi191

set_option autoImplicit false

/-- Proposition 6.6 L.2795–2802. Once the mixed development has reached
its entire domain, the source chart through zero gives a single classical
solution on the closed rectangle containing both strips. -/
theorem exteriorFullChart_solution_of_native
    {a b lo W Λ : ℝ} (hab : a < b) (hI : lo < W)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo W) (Icc (χ lo) (χ W)))
    (hbχ : b ≤ χ lo)
    {c : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (χ W)) (dataM a b (χ W)) centerLine c Ω r φ)
    (hDomain : d.domain = kM a b (χ W)) :
    IsDoubleNullSolution 3 Λ (kR a b lo W)
      (outgoingChartLapse (Icc lo W) χ d.lapse) (outgoingChartField χ d.radius)
      (outgoingChartField χ d.scalar) := by
  let I := Icc a b
  let J := Icc lo W
  let J' := Icc (χ lo) (χ W)
  let Q := kR a b lo W
  let Q' := kR a b (χ lo) (χ W)
  have hJ' : χ lo < χ W := hχ.strictMonoOn ⟨le_rfl,hI.le⟩ ⟨hI.le,le_rfl⟩ hI
  have hSub : Q' ⊆ d.domain := by
    rw [hDomain]
    intro p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbχ.trans hp.2.1),hp.2.2⟩
  have hDiff : UniqueDiffOn ℝ Q' := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hJ')
  have hId : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id I I :=
    ⟨ordConnected_Icc,ordConnected_Icc,
     ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,
     fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
     contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have hChart : IsNullReparam 4 id id χ χi I I J J' Q Q' := by
    refine ⟨hId,hχ,subset_rfl,?_⟩
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,χi p.2),⟨hp.1,hχ.mapsTo_inv hp.2⟩,Prod.ext rfl (hχ.rightInvOn hp.2)⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,hχ.mapsTo hp.2⟩
  apply (isDoubleNullSolution_reparam_iff (k := 3) hChart
    (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp (Model2.isDoubleNullSolution_mono d.solution hSub hDiff)
  intro p hp
  have hid := (hasDerivWithinAt_id p.1 I).derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)
  change d.lapse (p.1,χ p.2) =
    d.lapse (p.1,χ p.2)*derivWithin χ J p.2/(derivWithin id I p.1*derivWithin χ J p.2)
  rw [hid,one_mul,mul_div_cancel_right₀ _ (hχ.derivWithin_pos (by norm_num) hp.2).ne']

/-- Proposition 6.6 L.2795–2802. For the attained native source chart, the
strip trace identifies the scalar seam jets on the full exterior rectangle
and gives the cubic, quadratic and linear remainder on its outgoing edge.
The bound uses the exterior scalar third-derivative estimate. -/
theorem exteriorRenormalizedTrace_of_full_native_chart
    {a b lo W Λ C q : ℝ} (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hC : 0 ≤ C)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo W) (Icc (χ lo) (χ W)))
    (hbχ : b ≤ χ lo)
    {top : ℝ} (hTop : χ W = top)
    {c : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b top) (dataM a b top) centerLine c Ω r φ)
    (hDomain : d.domain = kM a b top)
    {datum : ℝ → ℝ} {φR : ℝ × ℝ → ℝ} :
    let D := kR a b lo W
    let Q := kR a b 0 W
    let S := kR a b lo 0
    let P := outgoingChartField χ d.scalar
    EqOn φR P Q →
    EqOn (fun w => P (b,w)) datum (Icc 0 W) →
    ContDiffOn ℝ 3 φR Q →
    (∀ p : ℝ × ℝ, p ∈ Q → |((partialV Q)^[3] φR) p| ≤ C*|p.1|^(3*(q+1))) →
    let ψ := fun u w => P (u,w) - ∑ j ∈ Finset.range 3, w^j/(j.factorial : ℝ)*
      ((partialV S)^[j] P) (u,0)
    (∀ u : ℝ, u ∈ Icc a b → ∀ j : ℕ, j ≤ 3 →
      ((partialV Q)^[j] φR) (u,0) = ((partialV S)^[j] P) (u,0)) ∧
    (∀ j : ℕ, j ≤ 3 → ((partialV S)^[j] P) (b,0) = iteratedDerivWithin j datum (Icc 0 W) 0) ∧
    ∀ w : ℝ, w ∈ Icc 0 W →
      |ψ b w| ≤ C*w^3*|b|^(3*(q+1)) ∧
      |derivWithin (ψ b) (Icc 0 W) w| ≤ C*w^2*|b|^(3*(q+1)) ∧
      |iteratedDerivWithin 2 (ψ b) (Icc 0 W) w| ≤ C*w*|b|^(3*(q+1)) := by
  subst top
  intro D Q S P hEq hDatum hφ hThird ψ
  have hDom := exteriorFullChart_solution_of_native hab (hlo.trans hW) hχ hbχ d hDomain
  have hSQ : S ⊆ D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hW.le⟩
  have hQD : Q ⊆ D := fun p hp => ⟨hp.1,hlo.le.trans hp.2.1,hp.2.2⟩
  have hEdge (u : ℝ) (hu : u ∈ Icc a b) :
      MapsTo (fun w => (u,w)) (Icc 0 W) Q := fun _ hw => ⟨hu,hw⟩
  have hUnique := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hDiff := uniqueDiffOn_Icc hW
  have hA : EqOn (fun w => φR (b,w)) datum (Icc 0 W) :=
    fun w hw => (hEq (hEdge b ⟨hab.le,le_rfl⟩ hw)).trans (hDatum hw)
  have hEdgeThird (w : ℝ) (hw : w ∈ Icc 0 W) :
      |iteratedDerivWithin 3 datum (Icc 0 W) w| ≤ C*|b|^(3*(q+1)) := by
    rw [← iteratedDerivWithin_congr hA hw,
      sourceSlice_partialV_jets hUnique hDiff (hEdge b ⟨hab.le,le_rfl⟩) hφ 3 le_rfl w hw]
    exact hThird (b,w) (hEdge b ⟨hab.le,le_rfl⟩ hw)
  obtain ⟨hMatch,hSum,hCorner,hBounds⟩ :=
    exteriorRenormalizedTrace_on_attained_development hab hlo hW hC hDom hSQ
      (fun _ hw => hQD (hEdge b ⟨hab.le,le_rfl⟩ hw)) hDatum hEdgeThird
  refine ⟨?_,hCorner,?_⟩
  · intro u hu j hj
    have h0 : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
    have hLeft := sourceSlice_partialV_jets hUnique hDiff (hEdge u hu) hφ j hj 0 h0
    have hRight := sourceSlice_partialV_jets hDom.2.1 hDiff
      (fun _ hw => hQD (hEdge u hu hw)) hDom.2.2.2.2.1 j hj 0 h0
    have hCong : iteratedDerivWithin j (fun z => φR (u,z)) (Icc 0 W) 0 =
        iteratedDerivWithin j (fun z => P (u,z)) (Icc 0 W) 0 :=
      iteratedDerivWithin_congr (fun _ hw => hEq (hEdge u hu hw)) h0
    exact hLeft.symm.trans (hCong.trans (hRight.trans (hMatch u hu j hj)))
  · have heq : (fun w => exteriorPsi (fun z => P (b,z))
        (fun j => ((partialV D)^[j] P) (b,0)) w) = ψ b :=
      funext (hSum b ⟨hab.le,le_rfl⟩)
    rw [← heq]
    exact hBounds

end CriticalCollapse.P66ExtA
