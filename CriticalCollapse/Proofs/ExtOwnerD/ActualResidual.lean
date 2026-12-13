module

public import CriticalCollapse.Proofs.ExtOwnerD.TopResidual
public import CriticalCollapse.Proofs.ExtOwnerD.TriangularJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-N: extraction of
the actual top transport residual. For g equal to the top scalar jet
minus its ingoing trace, the residual vanishes on B and has a jointly
continuous normal derivative. No residual hypothesis or top transverse
scalar derivative is introduced. -/
theorem p52pN_actualTopResidual {k n : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) (h0 : (0:ℝ) ∈ J)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n+1 ≤ k) :
    let D := I ×ˢ J
    let a := fun p => partialU D r p/r p
    let f := ((partialV D)^[n+1] φ)
    let m := Cm232.mixedV I D (n+1) φ
    let R := topScalarRemainder I D r φ n
    let g := fun p => f p-f (p.1,0)
    let gU := fun p => m p-m (p.1,0)
    let F := fun p => R p-R (p.1,0)+(a (p.1,0)-a p)*f (p.1,0)
    ContinuousOn g D ∧
    (∀ p ∈ D, HasDerivWithinAt (fun u => g (u,p.2)) (gU p) I p.1) ∧
    (∀ p ∈ D, 2*gU p+a p*g p=F p) ∧
    (∀ u ∈ I, F (u,0)=0) ∧
    ∃ FV : ℝ × ℝ → ℝ, NormalC1 I J F FV := by
  let D := I ×ˢ J
  let a := fun p => partialU D r p/r p
  let f := ((partialV D)^[n+1] φ)
  let m := Cm232.mixedV I D (n+1) φ
  let R := topScalarRemainder I D r φ n
  let g := fun p => f p-f (p.1,0)
  let gU := fun p => m p-m (p.1,0)
  let F := fun p => R p-R (p.1,0)+(a (p.1,0)-a p)*f (p.1,0)
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hM := P51x289.p51e3Mix hI hJ hIn hJn hs hrpos
  have hfc : ContinuousOn f D :=
    (Calc.contDiffOn_iterate_partialV hs.2.1 (n+1) 0
      (hs.2.2.2.2.1.of_le (by norm_cast; omega))).continuousOn
  have hfb := normalC1_bottom h0 hfc
  have hfd : ∀ p ∈ D, HasDerivWithinAt (fun u => f (u,p.2)) (m p) I p.1 := by
    intro p hp
    have hd := (hM.1 (n+1) (by omega) hn p hp).1
    have he := hd.derivWithin (hIU p.1 hp.1)
    change m p = _ at he
    rw [← he] at hd
    exact hd
  have heq : ∀ p ∈ D, 2*m p+a p*f p=R p := by
    intro p hp
    have hd := ((p52pJet hI hJ hIn hJn hp.2 hs hrpos).2.2.2 n hn p.1 hp.1).1
    have he := hd.derivWithin (hIU p.1 hp.1)
    change m p = _ at he
    rw [he]
    dsimp [a,f,R,topScalarRemainder]
    field_simp [(hrpos p hp).ne']
    ring
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_cast; have := hs.1; omega)
  have hru := normalC1_of_contDiffOn hs.2.1 (Calc.contDiffOn_partialU hs.2.1 hr2)
  have hri := (normalC1_of_contDiffOn hs.2.1 (hr2.of_le (by norm_num))).inv
    (fun p hp => (hrpos p hp).ne')
  have ha0 := hru.mul hri
  have ha : NormalC1 I J a
      (fun p => partialV D (partialU D r) p*(r p)⁻¹+
        partialU D r p*(-partialV D r p/(r p)^2)) :=
    ha0.congr (by intro p hp; dsimp [a]; rw [div_eq_mul_inv]) (fun p hp => rfl)
  obtain ⟨RV,hR⟩ := topScalarRemainder_normalC1 hI hJ hIn hJn hs hrpos hn
  have hF := (hR.sub (normalC1_bottom h0 hR.1)).add
    (((normalC1_bottom h0 ha.1).sub ha).mul hfb)
  change ContinuousOn g D ∧ _
  refine ⟨hfc.sub hfb.1,?_,?_,?_,⟨_,hF⟩⟩
  · intro p hp
    exact (hfd p hp).sub (hfd (p.1,0) ⟨hp.1,h0⟩)
  · intro p hp
    have he := heq p hp
    have he0 := heq (p.1,0) ⟨hp.1,h0⟩
    dsimp only [g,gU,F]
    nlinarith [he,he0]
  · intro u hu
    dsimp only [F]
    ring

end CriticalCollapse.ExtOwnerD
