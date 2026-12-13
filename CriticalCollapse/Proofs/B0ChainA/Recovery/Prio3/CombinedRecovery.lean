module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedFieldCalculus
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernelIntegral
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedContinuity
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceExtension

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory RiiOwnerC

/-- Recovery of the actual cancelled jet from its trace and source at
arXiv v1 L.1872. This calculus helper keeps the literal integral and obtains
both its sharp bound and joint extension with explicit coefficients. -/
theorem combinedThird_recovery {n : ℕ} (hn : 4 ≤ n) {c Λ uIn k C T : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hk : 0 < k) (hC : 0 ≤ C) (hT : 0 ≤ T)
    {O r φ G : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ (regionIIV n c Λ uIn) O r φ)
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eG : EqOn G (partialU (regionIIV n c Λ uIn)
      ((partialV (regionIIV n c Λ uIn))^[3] (fun q => Real.log (O q)+2*c*φ q)))
      (regionIIV n c Λ uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn,
      let X := |p.1|; let Y := |p.2|; let m := |uCurve c Λ (-|p.2|^(2*n))|;
      let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2);
      |partialU (regionIIV n c Λ uIn)
        ((partialV (regionIIV n c Λ uIn))^[3] (fun q => Real.log (O q)+2*c*φ q)) p| ≤
        C*(X^(3*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
          X^(-3/2:ℝ)*Y^((n:ℝ)-2)+X^(beta-3/2)*Y^((n:ℝ)-3)))
    (hcurve : ∀ p ∈ regionIIV n c Λ uIn,
      |p.2|=k*|uCurve c Λ (-|p.2|^(2*n))|^((6*(n:ℝ)-1)/(4*(n:ℝ)^2)))
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |(partialV (regionIIV n c Λ uIn))^[3] (fun q => Real.log (O q)+2*c*φ q)
        (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2)) :
    let P := regionIIV n c Λ uIn
    let J := fun q => Real.log (O q)+2*c*φ q
    (∀ p ∈ P, |(partialV P)^[3] J p| ≤ (T+C*(17+8/k))*
      (|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F ((partialV P)^[3] J) P := by
  intro P J
  let g := partialU P ((partialV P)^[3] J)
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hidentity (p : ℝ × ℝ) (hp : p ∈ P) :
      (partialV P)^[3] J p=(partialV P)^[3] J (uCurve c Λ (-|p.2|^(2*n)),p.2)+
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2) :=
    combinedThird_transport_integral hsol (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1
      (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom.2 c hc uIn huIn p hp
    have hneg : uCurve c Λ (-|p.2|^(2*n)) < 0 := SmallB151.uCurve_neg hΛ.ne
      (neg_neg_of_pos (pow_pos hY _)).ne
    have hseg := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
    have hInt := combinedThird_integral_bound (n:ℝ) (by exact_mod_cast hn)
      hseg.1 hneg hX1 hY hk hC (hcurve p hp) (by
        intro t ht
        have hh := hbound (t,p.2) (hseg.2 t ht)
        have htneg : t < 0 := ht.2.trans_lt hneg
        simpa only [abs_of_neg htneg,hc] using hh)
    have hmone : 1 ≤ |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm (hmX.trans hX1) (by norm_num)
    have ht := mul_le_mul_of_nonneg_left hmone (mul_nonneg hT (by positivity : 0 ≤ |p.2|^((n:ℝ)-2)))
    rw [hidentity p hp]
    have H := (abs_add_le _ _).trans (add_le_add (htrace p hp) hInt)
    rw [← hc] at H
    nlinarith only [H,ht,mul_nonneg hT (Real.rpow_nonneg (abs_nonneg p.1) (3*c^2+3))]
  · obtain ⟨Tr,hTr,eTr,_⟩ := combinedTrace_extension hn hc hΛ hT hsol htrace
    obtain ⟨I,hI,eI⟩ := combinedThird_integral_extension hn hc hΛ huIn hk hC hG eG hbound
      (fun p hp => (hcurve p hp).le)
    refine ⟨fun p => Tr p+I p,hTr.add hI,?_⟩
    intro p hp
    change Tr p+I p=_
    rw [eTr hp,eI hp]
    exact (hidentity p hp).symm

end CriticalCollapse.B0ChainARecovery.Prio3
