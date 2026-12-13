module

public import CriticalCollapse.Proofs.ExtOwnerD.JetCalculus

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-JET: the
actual boundary jets form a triangular linear ODE, first scalar, then
log-lapse, then radius. Every remainder displayed below uses lower jet
orders; all normal trace functions are C1, including the top order.
The initial values are the outgoing corner jets. -/
theorem p52pJet {k : ℕ} {Λ : ℝ} {I J : Set ℝ} {v : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) (hv : v ∈ J)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    let D := I ×ˢ J
    let ω := fun p => Real.log (Ω2 p)
    let jet := fun f i u => ((partialV D)^[i] f) (u,v)
    let mix := fun f i u => Cm232.mixedV I D i f (u,v)
    (∀ j ≤ k, ContDiffOn ℝ 1 (jet φ j) I ∧ ContDiffOn ℝ 1 (jet ω j) I) ∧
    (∀ j ≤ k+1, ContDiffOn ℝ 1 (jet r j) I) ∧
    (∀ u ∈ I, HasDerivWithinAt (jet r 1)
      ((Λ/2)*Ω2 (u,v)*r (u,v)) I u) ∧
    (∀ n : ℕ, n+1 ≤ k → ∀ u ∈ I,
      let jr := fun j => jet r j u
      let jl := fun j => jet Ω2 j u
      let jw := fun j => jet ω j u
      let jf := fun j => jet φ j u
      let mr := fun j => mix r j u
      let mf := fun j => mix φ j u
      HasDerivWithinAt (jet φ (n+1))
        (-partialU D r (u,v)/(2*r (u,v))*jf (n+1) -
          (jetTail n mr (fun j => jf (j+1)) +
            Bnc04b.auxiliaryJetProduct n (fun j => jr (j+1)) mf +
            2*jetTail n jr (fun j => mf (j+1)))/(2*r (u,v))) I u ∧
      HasDerivWithinAt (jet ω (n+1))
        (-partialU D φ (u,v)*jf (n+1) -
          jetTail n mf (fun j => jf (j+1))+(Λ/2)*jl n) I u ∧
      HasDerivWithinAt (jet r (n+2))
        ((Λ/2)*r (u,v)*Ω2 (u,v)*jw (n+1) +
          (Λ/2)*(r (u,v)*jetTail n jl (fun j => jw (j+1))+
            jetTail (n+1) jr jl)) I u) := by
  let D := I ×ˢ J
  let ω := fun p => Real.log (Ω2 p)
  let jet := fun f i u => ((partialV D)^[i] f) (u,v)
  let mix := fun f i u => Cm232.mixedV I D i f (u,v)
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hM := P51x289.p51e3Mix hI hJ hIn hJn hs hrpos
  have hC := boundary_jets_contDiffOn hI hJ hIn hJn hs hrpos hv
  change (∀ j ≤ k, ContDiffOn ℝ 1 (jet φ j) I ∧ ContDiffOn ℝ 1 (jet ω j) I) ∧
    (∀ j ≤ k+1, ContDiffOn ℝ 1 (jet r j) I) ∧ _
  refine ⟨fun j hj => ⟨hC.1 j hj,hC.2.1 j hj⟩,hC.2.2,?_,?_⟩
  · intro u hu
    convert hM.2.1 1 (by omega) (by omega) (u,v) ⟨hu,hv⟩ using 1
    dsimp [Ode4.bn08RadiusSource]
    ring
  · intro n hn u hu
    let p := (u,v)
    have hp : p ∈ D := ⟨hu,hv⟩
    let jr := fun j => jet r j u
    let jl := fun j => jet Ω2 j u
    let jw := fun j => jet ω j u
    let jf := fun j => jet φ j u
    let mr := fun j => mix r j u
    let mf := fun j => mix φ j u
    have hEq := restricted_mixed_hierarchy hI hJ hIn hJn hs hrpos hp
    have hm0 (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f D) :
        mix f 0 u = partialU D f p := Cm232.mixedV_eq_partialU hIU hs.2.1 hf hp
    have hr0 : mr 0 = partialU D r p := hm0 r (hs.2.2.2.1.of_le (by norm_cast; have := hs.1; omega))
    have hf0 : mf 0 = partialU D φ p := hm0 φ (hs.2.2.2.2.1.of_le (by norm_cast; have := hs.1; omega))
    have hφd := (hM.1 (n+1) (by omega) hn p hp).1
    have hωd := (hM.1 (n+1) (by omega) hn p hp).2
    have hrd := hM.2.1 (n+2) (by omega) (by omega) p hp
    have hφm : ((partialV D)^[n] (Ode4.bn08PhiSource D r φ)) p = mf (n+1) := by
      exact (hφd.derivWithin (hIU u hu)).symm
    have hωm : ((partialV D)^[n] (Ode4.bn08LogSource Λ D Ω2 φ)) p = mix ω (n+1) u := by
      exact (hωd.derivWithin (hIU u hu)).symm
    change HasDerivWithinAt (jet φ (n+1)) _ I u ∧
      HasDerivWithinAt (jet ω (n+1)) _ I u ∧ HasDerivWithinAt (jet r (n+2)) _ I u
    refine ⟨?_,?_,?_⟩
    · have he : 2*Bnc04b.auxiliaryJetProduct n jr (fun j => mf (j+1)) =
          -Bnc04b.auxiliaryJetProduct n mr (fun j => jf (j+1)) -
            Bnc04b.auxiliaryJetProduct n (fun j => jr (j+1)) mf := hEq.2.1 n hn
      rw [jetProduct_split n jr,jetProduct_split n mr,hr0] at he
      have hrnz := (hrpos p hp).ne'
      convert hφd using 1
      rw [show n+1-1=n by omega,hφm]
      change -partialU D r p/(2*r p)*jf (n+1)-
        (jetTail n mr (fun j => jf (j+1))+
          Bnc04b.auxiliaryJetProduct n (fun j => jr (j+1)) mf+
          2*jetTail n jr (fun j => mf (j+1)))/(2*r p) = mf (n+1)
      change 2*(r p*mf (n+1)+_) = -(partialU D r p*jf (n+1)+_)-_ at he
      field_simp
      nlinarith [he]
    · have he : mix ω (n+1) u =
          -Bnc04b.auxiliaryJetProduct n mf (fun j => jf (j+1))+(Λ/2)*jl n := hEq.2.2 n hn
      rw [jetProduct_split,hf0] at he
      convert hωd using 1
      rw [show n+1-1=n by omega,hωm,he]
      dsimp only [p]
      ring
    · have hl : jl (n+1) = Ω2 p*jw (n+1)+jetTail n jl (fun j => jw (j+1)) :=
        lapse_jet_triangular hJ hJn hs.2.1 hs.2.2.1 hs.2.2.2.2.2.1 hn hp
      have hΩ : ContDiffOn ℝ (n+1:ℕ) Ω2 D := hs.2.2.1.of_le (by exact_mod_cast hn)
      have hr : ContDiffOn ℝ (n+1:ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
      have hsrc : EqOn (Ode4.bn08RadiusSource Λ Ω2 r) (fun q => (Λ/2)*(r q*Ω2 q)) D := by
        intro q hq
        dsimp [Ode4.bn08RadiusSource]
        ring
      have he : ((partialV D)^[n+1] (Ode4.bn08RadiusSource Λ Ω2 r)) p =
          (Λ/2)*Bnc04b.auxiliaryJetProduct (n+1) jr jl := by
        rw [Calc.iterate_partialV_congr (n+1) hsrc hp,
          Bnc04b.auxiliaryNormal_const_mul hs.2.1 (n+1) (Λ/2) (hr.mul hΩ) p hp,
          Bnc04b.auxiliaryNormal_product hJ hJn hs.2.1 hr hΩ hp]
      rw [jetProduct_split,hl] at he
      convert hrd using 1
      rw [show n+2-1=n+1 by omega,he]
      change (Λ/2)*r p*Ω2 p*jw (n+1)+
        (Λ/2)*(r p*jetTail n jl (fun j => jw (j+1))+jetTail (n+1) jr jl) =
        (Λ/2)*(r p*(Ω2 p*jw (n+1)+jetTail n jl (fun j => jw (j+1)))+jetTail (n+1) jr jl)
      ring

end CriticalCollapse.ExtOwnerD
