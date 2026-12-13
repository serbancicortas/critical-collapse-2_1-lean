module

public import CriticalCollapse.Proofs.ExtOwnerD.RemainderJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-N:
the explicit Taylor remainder jets equal the actual frozen normal jets
of psi, and their mixed versions equal the actual u-slice derivatives.
Below top order the source partialU expression agrees as well. -/
theorem remainderJets_eq_actual {k : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) (h0 : (0:ℝ) ∈ J)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    let D := I ×ˢ J
    let c := fun i u => ((partialV D)^[i] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ j ≤ k, EqOn ((partialV D)^[j] ψ) (scalarRemainderJet k D φ j) D) ∧
    (∀ j ≤ k, EqOn (Cm232.mixedV I D j ψ) (mixedScalarRemainderJet k I D φ j) D) ∧
    (∀ j : ℕ, j+1 ≤ k → EqOn (partialU D ((partialV D)^[j] ψ))
      (mixedScalarRemainderJet k I D φ j) D) := by
  let D := I ×ˢ J
  let c := fun i u => ((partialV D)^[i] φ) (u,0)
  let dc := fun i u => Cm232.mixedV I D i φ (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hC := (boundary_jets_contDiffOn hI hJ hIn hJn hs hrpos h0).1
  have hc : ∀ i ≤ k, DifferentiableOn ℝ (c i) I :=
    fun i hi => (hC i hi).differentiableOn one_ne_zero
  have hdc : (fun i u => derivWithin (c i) I u)=dc := rfl
  have hnormal (j : ℕ) (hj : j ≤ k) : EqOn ((partialV D)^[j] ψ)
      (scalarRemainderJet k D φ j) D :=
    Ren227.iterate_partialV_sub_taylor (fun p hp => ⟨hp.1,mem_univ _⟩) hs.2.1 hs.2.2.2.2.1 c hc hj
  change (∀ j ≤ k, EqOn ((partialV D)^[j] ψ) (scalarRemainderJet k D φ j) D) ∧ _
  refine ⟨hnormal,?_,?_⟩
  · intro j hj p hp
    have he := Cm232.mixed_sub_taylor hIU hs.2.1 hs.2.2.2.2.1 c hc hj hp
      (Cm232.scalar_jet_differentiable_u hI hJ hIn hJn hs hrpos hj hp)
    rw [hdc] at he
    exact he
  · intro j hj p hp
    rw [Calc.partialU_congr (hnormal j (by omega)) hp]
    let f := fun q => ((partialV D)^[j] φ) q-Ren227.taylorVPart k c j q
    have hφj : ContDiffOn ℝ 1 ((partialV D)^[j] φ) D :=
      Calc.contDiffOn_iterate_partialV hs.2.1 j 1 (hs.2.2.2.2.1.of_le (by norm_cast; omega))
    have hfd : DifferentiableWithinAt ℝ f D p :=
      (hφj.differentiableOn one_ne_zero p hp).sub
        (Ren227.taylorVPart_differentiable (fun q hq => ⟨hq.1,mem_univ _⟩) k c hc j p hp)
    have hd := Calc.hasDerivWithinAt_slice_partialU hp.2 hfd
    have hd' := (Calc.hasDerivWithinAt_slice_partialU hp.2
      (hφj.differentiableOn one_ne_zero p hp)).sub (Cm232.taylor_hasDeriv_u hIU k c hc j hp.1)
    have he := hd.derivWithin (hIU p.1 hp.1)
    have he' := hd'.derivWithin (hIU p.1 hp.1)
    change derivWithin (fun s => f (s,p.2)) I p.1 = _ at he'
    have hmix := Cm232.mixedV_eq_partialU hIU hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast hj)) hp (n := j)
    change partialU D f p = _
    rw [← he,he',← hmix,hdc]
    rfl

end CriticalCollapse.ExtOwnerD
