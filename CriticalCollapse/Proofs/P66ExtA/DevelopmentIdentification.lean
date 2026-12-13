module

public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.P66ExtA.ExteriorData
public import CriticalCollapse.Proofs.P66ExtA.ExtraCommutationContracts
public import CriticalCollapse.Proofs.LocRi191.Continuation
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212 DoubleNull
set_option autoImplicit false

/-- Graph nodes P66-APP and P:exterior-region-epsilon-proposition
(P66-BOOTSTRAP §0.3): equality of fields on the closed
rectangle gives equality of every frozen outgoing iterate there. -/
theorem exterior_iterate_partialV_congr {Q : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} (he : EqOn f g Q) :
    ∀ j : ℕ, EqOn ((partialV Q)^[j] f) ((partialV Q)^[j] g) Q := by
  intro j
  induction j with
  | zero => exact he
  | succ j ih =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact partialV_congr ih hp

/-- Graph nodes P66-APP and P:exterior-region-epsilon-proposition
(P66-BOOTSTRAP §0.3; GT-CONT-U): iterated outgoing derivatives
on a closed subdomain agree with the ambient frozen derivatives through
the available classical order. The domain is not replaced by an open
neighbourhood, including at either characteristic edge. -/
theorem exterior_iterate_partialV_subset {D Q : Set (ℝ × ℝ)}
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ j ≤ n, EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q := by
  intro j hj
  induction j with
  | zero => intro p hp; rfl
  | succ j ih =>
    have he := ih (by omega)
    have hjf : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1
        (hf.of_le (by exact_mod_cast (show 1+j ≤ n by omega)))
    intro p hp
    simp only [Function.iterate_succ_apply']
    rw [partialV_congr he hp]
    exact Model2.partialV_subset hQD hQ hp
      (hjf.differentiableOn one_ne_zero p (hQD hp))

/-- Graph nodes P66-APP and P:exterior-region-epsilon-proposition
(P66-CLOSE §6; GT-CONT-U rectangle uniqueness): a full-width exterior
bootstrap development and an actual ambient solution with the same
attained characteristic data have the same fields and all available
outgoing jets on that rectangle. The actual restriction is itself a
maximal backward development. This discharges identification of two
supplied rectangle solutions; full-width existence and actual data
attainment remain the upstream source obligations. -/
theorem exteriorDevelopment_identify_actual
    {a b W Λ : ℝ} {k : ℕ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hab : a < b) (hW : 0 < W)
    (hD : IsDoubleNullSolution k Λ D Ω r φ)
    (hKD : exteriorRectangle a b W ⊆ D)
    (hr : ∀ p ∈ exteriorRectangle a b W, 0 < r p)
    (hdata :
      EqOn Ω (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 W) ∧
      EqOn r (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 W) ∧
      EqOn φ (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 W))
    (d : BackwardDevelopment k Λ (exteriorRectangle a b W) (dataR a b 0 W) ∅
      (fun _ => 0) (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2))
    (hd : d.domain = exteriorRectangle a b W) :
    (∃ e : BackwardDevelopment k Λ (exteriorRectangle a b W) (dataR a b 0 W) ∅
      (fun _ => 0) (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2),
      e.domain = exteriorRectangle a b W ∧
      e.lapse = Ω ∧ e.radius = r ∧ e.scalar = φ ∧ IsMaximalBackwardDevelopment e) ∧
    EqOn d.lapse Ω (exteriorRectangle a b W) ∧
    EqOn d.radius r (exteriorRectangle a b W) ∧
    EqOn d.scalar φ (exteriorRectangle a b W) ∧
    (∀ j ≤ k,
      EqOn ((partialV (exteriorRectangle a b W))^[j] d.scalar)
        ((partialV D)^[j] φ) (exteriorRectangle a b W)) ∧
    (∀ j ≤ k,
      EqOn ((partialV (exteriorRectangle a b W))^[j] (fun p => Real.log (d.lapse p)))
        ((partialV D)^[j] (fun p => Real.log (Ω p))) (exteriorRectangle a b W)) ∧
    (∀ j ≤ k+1,
      EqOn ((partialV (exteriorRectangle a b W))^[j] d.radius)
        ((partialV D)^[j] r) (exteriorRectangle a b W)) ∧
    (∀ j < k,
      EqOn (partialU (exteriorRectangle a b W)
          ((partialV (exteriorRectangle a b W))^[j] d.scalar))
        (partialU D ((partialV D)^[j] φ)) (exteriorRectangle a b W)) ∧
    EqOn (partialU (exteriorRectangle a b W) d.radius)
      (partialU D r) (exteriorRectangle a b W) := by
  let K := exteriorRectangle a b W
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  have hdataK : dataR a b 0 W ⊆ K := by
    rintro p (hp | hp)
    · exact ⟨by rw [hp.1]; exact right_mem_Icc.mpr hab.le,hp.2⟩
    · exact ⟨hp.1,by rw [hp.2]; exact left_mem_Icc.mpr hW.le⟩
  let e : BackwardDevelopment k Λ K (dataR a b 0 W) ∅
      (fun _ => 0) (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2) := {
    domain := K, lapse := Ω, radius := r, scalar := φ,
    sub := Subset.rfl,
    relativeOpen := ⟨univ,isOpen_univ,by simp⟩,
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩,
    contains := hdataK,
    solution := Model2.isDoubleNullSolution_mono hD hKD hK,
    data := hdata,
    positive := fun p hp _ => hr p hp,
    centre := by rintro p ⟨hp,hp'⟩; exact False.elim hp' }
  have hmax : IsMaximalBackwardDevelopment e := by
    intro f hf _ _ _
    exact Subset.antisymm f.sub hf
  have heq := gtContU_rectangle_overlap (show BackwardDevelopment k Λ
    (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2) from d) e
  have hΩ : EqOn d.lapse Ω K := fun p hp => heq.1 ⟨hd ▸ hp,hp⟩
  have hrad : EqOn d.radius r K := fun p hp => heq.2.1 ⟨hd ▸ hp,hp⟩
  have hφ : EqOn d.scalar φ K := fun p hp => heq.2.2 ⟨hd ▸ hp,hp⟩
  have iter_congr {f g : ℝ × ℝ → ℝ} (he : EqOn f g K) :
      ∀ j : ℕ, EqOn ((partialV K)^[j] f) ((partialV K)^[j] g) K := by
    intro j
    induction j with
    | zero => exact he
    | succ j ih =>
      intro p hp
      simp only [Function.iterate_succ_apply']
      exact partialV_congr ih hp
  have φjets := exterior_iterate_partialV_subset hKD hK hD.2.1 hD.2.2.2.2.1
  have rjets := exterior_iterate_partialV_subset hKD hK hD.2.1 hD.2.2.2.1
  have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω p)) D :=
    hD.2.2.1.log (fun p hp => (hD.2.2.2.2.2.1 p hp).ne')
  have ωjets := exterior_iterate_partialV_subset hKD hK hD.2.1 hlog
  have ωeq : EqOn (fun p => Real.log (d.lapse p)) (fun p => Real.log (Ω p)) K :=
    fun p hp => congrArg Real.log (hΩ hp)
  refine ⟨⟨e,rfl,rfl,rfl,rfl,hmax⟩,hΩ,hrad,hφ,
    (fun j hj => (iter_congr hφ j).trans (φjets j hj)),
    (fun j hj => (iter_congr ωeq j).trans (ωjets j hj)),
    (fun j hj => (iter_congr hrad j).trans (rjets j hj)),?_,?_⟩
  · intro j hj p hp
    have hjφ : ContDiffOn ℝ 1 ((partialV D)^[j] φ) D :=
      Calc.contDiffOn_iterate_partialV hD.2.1 j 1
        (hD.2.2.2.2.1.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    rw [partialU_congr ((iter_congr hφ j).trans (φjets j (by omega))) hp]
    exact Model2.partialU_subset hKD hK hp
      (hjφ.differentiableOn one_ne_zero p (hKD hp))
  · intro p hp
    rw [partialU_congr hrad hp]
    exact Model2.partialU_subset hKD hK hp
      (hD.2.2.2.1.differentiableOn (by simp) p (hKD hp))

end CriticalCollapse.P66ExtA
