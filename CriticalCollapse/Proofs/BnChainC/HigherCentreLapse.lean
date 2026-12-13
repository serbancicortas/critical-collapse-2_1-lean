module

public import CriticalCollapse.Proofs.BnChainC.CentreLapse
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt DoubleNull

/-- Graph node BNC-08#step-4, commuted lapse equation
: one u derivative of the frozen lapse
equation uses only the source C3 regularity. -/
theorem bnc08_lapse_uuv {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D (fun q => Real.log (Ω q)))) p =
      -(partialU D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialU D (partialV D φ) p)+Λ/2*partialU D Ω p := by
  have hD := hs.2.1
  have cφ := hs.2.2.2.2.1
  have du := (contDiffOn_partialU (n := 2) cφ hD).differentiableOn (by norm_num) p hp
  have dv := (contDiffOn_partialV (n := 2) cφ hD).differentiableOn (by norm_num) p hp
  have dΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have he : EqOn (partialU D (partialV D (fun q => Real.log (Ω q))))
      (fun q => (-1)*(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q) D := by
    intro q hq
    linarith [(hs.2.2.2.2.2.2 q hq).2.2.1]
  rw [partialU_congr he hp,
    partialU_add (f := fun q => (-1)*(partialU D φ q*partialV D φ q))
      (g := fun q => (Λ/2)*Ω q) (hD p hp) ((du.fun_mul dv).const_mul (-1)) (dΩ.const_mul (Λ/2)),
    GT03.partialU_const_mul (-1) (hD p hp) (du.fun_mul dv),
    GT03.partialU_const_mul (Λ/2) (hD p hp) dΩ,
    partialU_mul (f := partialU D φ) (g := partialV D φ) (hD p hp) du dv]
  ring

/-- Graph node BNC-08#step-4, centre initial value
: the third pure-u lapse jet is derived
from Ray u, the centre trace and the commuted lapse equation. It
depends only on second scalar jets already bounded by BNC09-THM;
no third centre lapse value is imposed as a hypothesis. -/
theorem bnc08_centre_lapse_third {Λ a b : ℝ} (hab : a < b)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle a b) Ω r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle a b) r)
    (hΩ : ∀ t ∈ Icc a b, Ω (t,t)=1) :
    ∀ t ∈ Icc a b,
      partialU (centreTriangle a b) (partialU (centreTriangle a b)
        (partialU (centreTriangle a b) (fun p => Real.log (Ω p)))) (t,t) =
      3*partialU (centreTriangle a b) φ (t,t)*
        (partialU (centreTriangle a b) (partialU (centreTriangle a b) φ) (t,t)+
          partialU (centreTriangle a b) (partialV (centreTriangle a b) φ) (t,t)) := by
  let D := centreTriangle a b
  let ω := fun p => Real.log (Ω p)
  have hD := hs.2.1
  have cω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have cφ := hs.2.2.2.2.1
  have cωu := contDiffOn_partialU (n := 2) cω hD
  have cωuu := contDiffOn_partialU (n := 1) cωu hD
  have cφu := contDiffOn_partialU (n := 2) cφ hD
  let H := fun p => partialU D (partialU D ω) p-(partialU D φ p)^2+Λ/2
  have dH : DifferentiableOn ℝ H D :=
    ((cωuu.sub ((cφu.of_le (by norm_num)).pow 2)).add contDiffOn_const).differentiableOn one_ne_zero
  have hz : ∀ t, (t,t) ∈ D → H (t,t)=0 := by
    intro t ht
    have he := (bnc08_centre_lapse_values hab hs hnorm hΩ t ⟨ht.1,ht.2.2⟩).2.2
    dsimp only [H,ω,D]
    linarith
  intro t ht
  have hp : (t,t) ∈ D := ⟨ht.1,le_rfl,ht.2⟩
  have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t := by
    change UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ centreTriangle a b} t
    rw [Bnc181.centreTriangle_diag]
    exact uniqueDiffOn_Icc hab t ht
  have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (dH _ hp) hz hdiag (hD _ hp) hp
  have dωuu := cωuu.differentiableOn one_ne_zero _ hp
  have dφu := cφu.differentiableOn (by norm_num) _ hp
  have hU : partialU D H (t,t) =
      partialU D (partialU D (partialU D ω)) (t,t)-
        2*partialU D φ (t,t)*partialU D (partialU D φ) (t,t) := by
    dsimp only [H]
    rw [partialU_add (f := fun p => partialU D (partialU D ω) p-(partialU D φ p)^2)
        (g := fun _ => Λ/2) (hD _ hp) (dωuu.sub (dφu.pow 2)) (differentiableWithinAt_const (Λ/2)),
      partialU_sub (f := partialU D (partialU D ω)) (g := fun p => (partialU D φ p)^2)
        (hD _ hp) dωuu (dφu.pow 2),partialU_sq (hD _ hp) dφu]
    simp [partialU,D]
  have hV : partialV D H (t,t) =
      partialV D (partialU D (partialU D ω)) (t,t)-
        2*partialU D φ (t,t)*partialV D (partialU D φ) (t,t) := by
    dsimp only [H]
    rw [partialV_add (f := fun p => partialU D (partialU D ω) p-(partialU D φ p)^2)
        (g := fun _ => Λ/2) (hD _ hp) (dωuu.sub (dφu.pow 2)) (differentiableWithinAt_const (Λ/2)),
      partialV_sub (f := partialU D (partialU D ω)) (g := fun p => (partialU D φ p)^2)
        (hD _ hp) dωuu (dφu.pow 2),partialV_sq (hD _ hp) dφu]
    simp [partialV,D]
  have hcommφ := partialU_partialV_comm (cφ.of_le (by norm_num)) hD hp
    (mem_closure_interior_centreTriangle hab hp)
  have hcommω : partialV D (partialU D (partialU D ω)) (t,t) =
      partialU D (partialU D (partialV D ω)) (t,t) := by
    have he := GGGou2.wordPartial_eq_canonical hD
      (fun p hp => mem_closure_interior_centreTriangle hab hp)
      [false,true,true] cω (by simp) hp
    simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using he
  have hval := bnc08_centre_lapse_values hab hs hnorm hΩ t ht
  have hΩu : partialU D Ω (t,t)=0 := by
    have he := GT03.partialU_log (hD _ hp)
      (hs.2.2.1.differentiableOn (by norm_num) _ hp) (by rw [hΩ t ht]; norm_num)
    rw [hΩ t ht] at he
    simpa using he.symm.trans hval.1
  have hru := CentreExt.partialU_eq_neg_half_of_centre
    (hs.2.2.2.1.differentiableOn (by norm_num) _ hp)
    (fun s hs' => by
      have hm : (s,s) ∈ D ∩ centerLine := ⟨hs',rfl⟩
      rw [← hnorm.1] at hm
      exact hm.2) hp hdiag (hnorm.2 t hp)
  have hr0 : r (t,t)=0 := by
    have hm : (t,t) ∈ D ∩ centerLine := ⟨hp,rfl⟩
    rw [← hnorm.1] at hm
    exact hm.2
  have hφeq : partialU D φ (t,t)=partialV D φ (t,t) := by
    have he := (hs.2.2.2.2.2.2 _ hp).1
    rw [hr0,hru,hnorm.2 t hp] at he
    linarith
  have hlapse := bnc08_lapse_uuv hs hp
  change partialU D (partialU D (partialV D ω)) (t,t)=_ at hlapse
  rw [hΩu,← hφeq] at hlapse
  rw [hU,hV,hcommω,← hcommφ] at hsum
  change partialU D (partialU D (partialU D ω)) (t,t)=_
  nlinarith

end CriticalCollapse.BnChainC
