module

public import CriticalCollapse.Proofs.Gt10Fix169.Main
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Goursat GtCore148 Gt10Fix169 GGGou2

/-- Graph node BNC09-Rp-LOC#marching, characteristic constraints
: both actual characteristic traces of a frozen
solution satisfy the literal one-dimensional Ray equations, including
closed edge endpoints. No edge constraint is independently assumed. -/
theorem bnc09RpLoc_trace_constraints {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {r ω φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (ω p)) r φ) :
    (∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) (fun s => (r (s,v₀),ω (s,v₀),φ (s,v₀))) u=0) ∧
    (∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) (fun s => (r (u₀,s),ω (u₀,s),φ (u₀,s))) v=0) := by
  let D := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let X := fun p => (r p,ω p,φ p)
  have logeq : (fun p => Real.log (Real.exp (ω p)))=ω := by
    funext p
    exact Real.log_exp _
  have hw : ContDiffOn ℝ 3 ω D := by
    have hh := hs.2.2.1.log (fun p _ => (Real.exp_pos (ω p)).ne')
    rwa [logeq] at hh
  have cx : ContDiffOn ℝ 2 X D :=
    (hs.2.2.2.1.of_le (by norm_num)).prodMk
      ((hw.of_le (by norm_num)).prodMk (hs.2.2.2.2.1.of_le (by norm_num)))
  constructor
  · intro u hu'
    have he := gt10_constraintU_trace hu hv cx hu'
    have hh := (GtMisc.gt22_pureRadius_equations hs (p := (u,v₀)) ⟨hu',left_mem_uIcc⟩).1
    rw [logeq] at hh
    rw [← he]
    dsimp only [GT03.constraintU,X]
    simp only [Real.log_exp]
    linear_combination hh
  · intro v hv'
    have he := gt10_constraintV_trace hu hv cx hv'
    have hh := (GtMisc.gt22_pureRadius_equations hs (p := (u₀,v)) ⟨left_mem_uIcc,hv'⟩).2
    rw [logeq] at hh
    rw [← he]
    dsimp only [GT03.constraintV,X]
    simp only [Real.log_exp]
    linear_combination hh

/-- Graph node BNC09-Rp-LOC#marching, actual new strip
. The fixed source width is computed from
the common data bound before the march. Its clipped placement gives
a genuine C3 solution with C4 radius, both exact characteristic data,
the source r0 margin and uniqueness on the new strip. Direction is
past-u/future-v in the original null coordinates. -/
theorem bnc09RpLoc_new_strip {Λ c H ρ D s : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hD : 0 ≤ D) (_hs0 : 0 ≤ s) (hsH : s < H) :
    let a := aStarGT10 |Λ| (ρ/16) H D
    let e := min (s+a) H
    ∀ (XB XL : ℝ → ℝ × ℝ × ℝ),
      XB (c-s)=XL (c+ρ/2) →
      (∀ v ∈ Icc (c+ρ/2) (c+H), 2*(ρ/16) ≤ (XL v).1) →
      ContDiffOn ℝ 3 XB (Icc (c-e) (c-s)) →
      ContDiffOn ℝ 3 XL (Icc (c+ρ/2) (c+H)) →
      ContDiffOn ℝ 4 (fun u => (XB u).1) (Icc (c-e) (c-s)) →
      ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc (c+ρ/2) (c+H)) →
      (∀ u ∈ Icc (c-e) (c-s), ‖derivWithin XB (Icc (c-e) (c-s)) u‖ ≤ D) →
      (∀ v ∈ Icc (c+ρ/2) (c+H), ‖XL v‖ ≤ D ∧
        ‖derivWithin XL (Icc (c+ρ/2) (c+H)) v‖ ≤ D) →
      (∀ u ∈ Icc (c-e) (c-s), edgeRay (Icc (c-e) (c-s)) XB u=0) →
      (∀ v ∈ Icc (c+ρ/2) (c+H), edgeRay (Icc (c+ρ/2) (c+H)) XL v=0) →
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H))
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H), ρ/16 ≤ (X p).1) ∧
        (∀ v ∈ Icc (c+ρ/2) (c+H), X (c-s,v)=XL v) ∧
        (∀ u ∈ Icc (c-e) (c-s), X (u,c+ρ/2)=XB u) ∧
        ∀ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H)) Ω r φ →
          (∀ p ∈ Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H), ρ/16 ≤ r p) →
          (∀ v ∈ Icc (c+ρ/2) (c+H), Ω (c-s,v)=Real.exp (XL v).2.1 ∧
            r (c-s,v)=(XL v).1 ∧ φ (c-s,v)=(XL v).2.2) →
          (∀ u ∈ Icc (c-e) (c-s), Ω (u,c+ρ/2)=Real.exp (XB u).2.1 ∧
            r (u,c+ρ/2)=(XB u).1 ∧ φ (u,c+ρ/2)=(XB u).2.2) →
          ∀ p ∈ Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H),
            Ω p=Real.exp (X p).2.1 ∧ r p=(X p).1 ∧ φ p=(X p).2.2 := by
  intro a e XB XL hc hr hXB hXL hrB hrL hdB hdL rayB rayL
  have hH : 0 < H := hρ.trans hρH
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) (by positivity) hH.le hD
  have hse : s < e := lt_min (by linarith) hsH
  have hue : c-s ≠ c-e := by linarith
  have hve : c+ρ/2 ≠ c+H := by linarith
  have huI : uIcc (c-s) (c-e)=Icc (c-e) (c-s) := uIcc_of_ge (by linarith)
  have hvI : uIcc (c+ρ/2) (c+H)=Icc (c+ρ/2) (c+H) := uIcc_of_le (by linarith)
  have dat : GoursatData (c-s) (c-e) (c+ρ/2) (c+H)
      XB (derivWithin XB (uIcc (c-s) (c-e)))
      XL (derivWithin XL (uIcc (c+ρ/2) (c+H))) D := by
    refine ⟨?_,?_,?_,?_,hc,?_⟩
    · intro u hu
      rw [huI] at hu ⊢
      exact (hXB.differentiableOn (by norm_num) u hu).hasDerivWithinAt
    · intro v hv
      rw [hvI] at hv ⊢
      exact (hXL.differentiableOn (by norm_num) v hv).hasDerivWithinAt
    · rw [huI]
      exact (hXB.derivWithin (m := 1) (uniqueDiffOn_Icc (by linarith)) (by norm_num)).continuousOn
    · rw [hvI]
      exact (hXL.derivWithin (m := 1) (uniqueDiffOn_Icc (by linarith)) (by norm_num)).continuousOn
    · simpa only [huI] using hdB
  have short : |(c-e)-(c-s)| ≤ a := by
    rw [abs_of_nonpos (by linarith : (c-e)-(c-s) ≤ 0)]
    have he := min_le_left (s+a) H
    change e ≤ s+a at he
    linarith
  have long : |(c+H)-(c+ρ/2)| ≤ H := by
    rw [abs_of_nonneg (by linarith : 0 ≤ (c+H)-(c+ρ/2))]
    linarith
  simpa only [huI,hvI] using GtCore148.gt10 hue hve le_rfl (by positivity : 0<ρ/16) hD dat
    (by simpa only [hvI] using fun v hv => (hdL v hv).1)
    (by simpa only [hvI] using fun v hv => (hdL v hv).2)
    (by simpa only [hvI] using hr) long short 3 (by norm_num)
    (by rw [huI]; exact hXB)
    (by rw [hvI]; exact hXL)
    (by rw [huI]; exact hrB)
    (by rw [hvI]; exact hrL)
    (by simpa only [huI] using rayB) (by simpa only [hvI] using rayL)

end CriticalCollapse.BnChainA
