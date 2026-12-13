module

public import CriticalCollapse.Proofs.BnChainC.CornerIdentification
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt DoubleNull GGGou2

/-- Graph node BNC09-Rp-ID, comparison-class verification
: the frozen source solution on the quadrant
belongs to the actual R'-LOC uniqueness class. In particular all
three required slice equations, including the divided scalar equation
off the vertex, are derived from the five frozen equations. -/
theorem bnc09RpId_quadrant_class {Λ c η : ℝ} (hη : 0 < η)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (bnc09Quadrant c η) Ω r φ)
    (hpos : ∀ p ∈ bnc09Quadrant c η, p ≠ (c,c) → 0 < r p) :
    bnc09QuadrantClass Λ c η r (fun p => Real.log (Ω p)) φ := by
  let D := bnc09Quadrant c η
  have hIn : (Icc (c-η) c).Nontrivial :=
    ⟨c-η,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
  have hJn : (Icc c (c+η)).Nontrivial :=
    ⟨c,⟨le_rfl,by linarith⟩,c+η,⟨by linarith,le_rfl⟩,by linarith⟩
  have hD := hs.2.1
  have hcl : D ⊆ closure (interior D) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hIn hJn).2
  have cr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have cφ : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have cω : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have mixed {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
      (p : ℝ × ℝ) (hp : p ∈ D) :
      HasDerivWithinAt (fun v => partialU D f (p.1,v))
        (partialU D (partialV D f) p) (Icc c (c+η)) p.2 := by
    have he := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((contDiffOn_partialU (n := 1) hf hD).differentiableOn one_ne_zero p hp)
    change HasDerivWithinAt _ (partialV D (partialU D f) p) _ _ at he
    rw [Calc.partialV_partialU_comm hD hcl hf hp] at he
    exact he
  refine ⟨cr,cω.of_le (by norm_num),cφ.of_le (by norm_num),hpos,?_,?_,?_⟩
  · intro p hp
    have he := mixed cr p hp
    have hw := (hs.2.2.2.2.2.2 p hp).2.1
    have hx : Real.exp (Real.log (Ω p))=Ω p :=
      Real.exp_log (hs.2.2.2.2.2.1 p hp)
    rw [hx]
    convert he using 1
    linarith
  · intro p hp
    have he := mixed cω p hp
    have hw := (hs.2.2.2.2.2.2 p hp).2.2.1
    rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]
    convert he using 1
    linarith
  · intro p hp hpc
    have he := mixed cφ p hp
    have hw := (hs.2.2.2.2.2.2 p hp).1
    convert he using 1
    apply (div_eq_iff (mul_ne_zero (by norm_num) (hpos p hp hpc).ne')).mpr
    linarith

/-- Graph node BNC09-Rp-ID, complete
chosen-R'-LOC conditional identification from an actual frozen
backward solution. The comparison class and every slice equation
are derived, rather than imposed as an extra hypothesis. The full
R'-LOC conclusion is retained verbatim from the earlier export. -/
theorem bnc09RpId_from_solution
    {Λ c η C : ℝ} {a : ℝ → ℝ}
    {rX ωX φX rS ωS φS rB ωB φB : ℝ × ℝ → ℝ}
    {rCone ωCone φCone : ℝ → ℝ}
    (hBnc09RpLoc : 0 < η ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-η) c (c+η))
        (fun p => Real.exp (ωX p)) rX φX ∧
      ContDiffOn ℝ 3 ωX (bnc04Domain (c-η) c (c+η)) ∧
      (∀ wp ww wr : List Bool, wp.length=3 → ww.length=3 → wr.length=4 →
        ∀ p ∈ bnc09Quadrant c η,
          |wordPartial (bnc04Domain (c-η) c (c+η)) wp φX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) ww ωX p| +
          |wordPartial (bnc04Domain (c-η) c (c+η)) wr rX p| ≤ C) ∧
      EqOn rX rS (centreTriangle (c-η) c) ∧
      EqOn ωX ωS (centreTriangle (c-η) c) ∧
      EqOn φX φS (centreTriangle (c-η) c) ∧
      (∀ v ∈ Icc c (c+η), rX (c,v)=rCone v ∧
        ωX (c,v)=ωCone v ∧ φX (c,v)=φCone v) ∧
      ∀ r' ω' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle (c-η) c)
          (fun p => Real.exp (ω' p)) r' φ' →
        (∀ p ∈ centreTriangle (c-η) c, p.1 < p.2 → 0 < r' p) →
        (∀ t ∈ Icc (c-η) c, r' (t,t)=0 ∧
          partialV (centreTriangle (c-η) c) r' (t,t)=1/2 ∧
          ω' (t,t)=0 ∧ φ' (t,t)=a t) →
        bnc09QuadrantClass Λ c η r' ω' φ' →
        (∀ v ∈ Icc c (c+η), r' (c,v)=rCone v ∧
          ω' (c,v)=ωCone v ∧ φ' (c,v)=φCone v) →
        ∀ p ∈ bnc04Domain (c-η) c (c+η),
          r' p=rX p ∧ ω' p=ωX p ∧ φ' p=φX p)
    (hB : IsDoubleNullSolution 2 Λ (bnc04Domain (c-η) c (c+η))
      (fun p => Real.exp (ωB p)) rB φB)
    (hpos : ∀ p ∈ bnc04Domain (c-η) c (c+η), p.1 < p.2 → 0 < rB p)
    (hcen : ∀ t ∈ Icc (c-η) c, rB (t,t)=0 ∧
      partialV (centreTriangle (c-η) c) rB (t,t)=1/2 ∧
      ωB (t,t)=0 ∧ φB (t,t)=a t)
    (hCone : ∀ v ∈ Icc c (c+η), rB (c,v)=rCone v ∧
      ωB (c,v)=ωCone v ∧ φB (c,v)=φCone v) :
    EqOn rB rX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn ωB ωX (bnc04Domain (c-η) c (c+η)) ∧
      EqOn φB φX (bnc04Domain (c-η) c (c+η)) := by
  have hη := hBnc09RpLoc.1
  have hTK : centreTriangle (c-η) c ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,by linarith [hp.2.2]⟩
  have hQK : bnc09Quadrant c η ⊆ bnc04Domain (c-η) c (c+η) := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2⟩
  have hBT := Model2.isDoubleNullSolution_mono hB hTK
    (uniqueDiffOn_centreTriangle (by linarith : c-η<c))
  have hBQ := Model2.isDoubleNullSolution_mono hB hQK (uniqueDiffOn_bnc09Quadrant hη)
  have hQlog := bnc09RpId_quadrant_class hη hBQ (fun p hp hpc => by
    apply hpos p (hQK hp)
    by_contra h
    have he : p.1=p.2 := le_antisymm (hp.1.2.trans hp.2.1) (le_of_not_gt h)
    apply hpc
    apply Prod.ext <;> linarith [hp.1.2,hp.2.1])
  have hQ : bnc09QuadrantClass Λ c η rB ωB φB := by
    simpa only [Real.log_exp] using hQlog
  exact bnc09RpId_of_inputs hBnc09RpLoc hBT
    (fun p hp => hpos p (hTK hp)) hcen hQ hCone

end CriticalCollapse.BnChainC
