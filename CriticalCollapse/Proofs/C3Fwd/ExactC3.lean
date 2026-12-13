module

public import CriticalCollapse.Proofs.C3Fwd.ScopedTargets

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set CextO Upg277 YClass MeasureTheory CentreExt
open scoped ENNReal

/-- The interval Sobolev class W^{4,p} on the classical C3 representatives
used in H4-CHECK L253–273 and C3-FUTURE-CENTRE L294,502. The third
within-interval jet is absolutely continuous and all jets through order
four belong to Lp. For a C3 representative the weak-derivative identities
follow from `Upg277.h4Area_weak_H4_of_ac`; they are not extra premises.
H4 is this class at p=2. This is a source function space, not a bundle
of node conclusions. -/
def MemIntervalW4p (p R : ℝ) (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f (Icc 0 R)) 0 R ∧
  ∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f (Icc 0 R))
    (ENNReal.ofReal p) (volume.restrict (Icc 0 R))

/-- Graph node C3-D1, source Sobolev interpretation (H4-CHECK L253–273):
classical C3 representatives in the interval Sobolev class satisfy every
weak derivative identity through order four. These identities follow
inside the proof and are absent from the node conclusion. -/
theorem memIntervalW4p_weak {p R : ℝ} {f : ℝ → ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 3 f (Icc 0 R)) (hW : MemIntervalW4p p R f) :
    ∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc 0 R) →
      ψ 0=0 → ψ R=0 →
      (∫ x in 0..R, iteratedDerivWithin j f (Icc 0 R) x*derivWithin ψ (Icc 0 R) x) =
        -(∫ x in 0..R, iteratedDerivWithin (j+1) f (Icc 0 R) x*ψ x) := by
  exact Upg277.h4Area_weak_H4_of_ac hR hf hW.1

/-- Graph node C3-D1, coordinate and function-class transport
(C3-FUTURE-CENTRE L450–452,502). This analytic helper uses only the
area C3/Holder, AC, Lp and smoothness clauses; its conclusion is exactly
the source model-gauge classes, without extra weak/weighted outputs. -/
theorem c3D1_transport_classes {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ}
    (hR : 0 < forwardRadius rbg V0 ε) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    let J := Icc 0 R
    ContDiffOn ℝ 3 d J →
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) →
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 d J) 0 R →
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
      (ENNReal.ofReal p) (volume.restrict J)) →
    ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (rbg (Elem.uEps ε,0))) →
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f) := by
  dsimp only
  intro hd hHol hac hp hs
  obtain ⟨hf,K,hK⟩ := CextO3.c3D1_of_area_input hR hd hHol
  obtain ⟨hα0,hα1,hY,_⟩ := CextO2.classicalContinuation_dataClass
    (by positivity : 0 < 2*forwardRadius rbg V0 ε)
    (CextO.forwardHolderExponent_gt_half n) hf hK
  have hs' : ∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun v => forwardDatum n rbg φbg V0 ε (v/2)) (Icc 0 (2*ρ1)) := by
    intro ρ1 hρ1
    exact hs.comp (by fun_prop)
      (fun v hv => ⟨by linarith only [hv.1],by linarith only [hv.2,hρ1.2]⟩)
  have hp' (hn : n=4) := (Upg277.c3D1_model_sobolev_of_area_inputs hR hd hac (hp hn)).2
  let R := forwardRadius rbg V0 ε
  let f := fun v => forwardDatum n rbg φbg V0 ε (v/2)
  let α := min (forwardHolderExponent n) (3/4)
  have hR2 : 0 < 2*R := by dsimp [R]; positivity
  have hLow := CextO2.thirdHolder_reduceExponent hR2
    (min_le_left (forwardHolderExponent n) (3/4)) hK
  have hBdd : BddAbove (holderSet α (2*R) (iteratedDerivWithin 3 f (Icc 0 (2*R)))) := by
    refine ⟨max K 0*(2*R)^(forwardHolderExponent n-α),?_⟩
    rintro q ⟨x,hx,y,hy,hxy,rfl⟩
    have hpos : 0 < |x-y|^α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α
    exact (div_le_iff₀ hpos).mpr (hLow x hx y hy)
  refine ⟨hf,K,hK,hs',hα0,hα1,hY,(Centre.c3Classes_c3alpha_subset hR2 hf hBdd).2,?_⟩
  intro hn p hp0 hpmax
  exact ⟨(hp' hn).1,fun j hj => (hp' hn).2.1 j hj p hp0 hpmax⟩

/-- Graph node C3-D1 (C3-FUTURE-CENTRE L450–452,502): exact source
conclusion from the full H4-AREA family conclusion. The family has already
been shrunk below epsilon_F. No supplementary
Sobolev, weak-identity or weighted conclusion is imposed on C3-D1. -/
theorem c3D1_of_exact_h4Area {n : ℕ} (hn : 4 ≤ n) {Λ V0 uIn εfam UF : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} {P Γ : Set (ℝ × ℝ)}
    (hΛ : Λ < 0) (hV0 : 0 < V0) (hUF : 0 < UF) (hUF1 : UF < 1)
    (hB0Rpos :
      (∀ p ∈ P \ Γ, 0 < rbg p) ∧
      ∀ p ∈ P51x289.exterior uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1|/2 ≤ rbg (p.1,0) ∧ 0 < |p.1|/2)
    (hH4Area : ∀ ε ∈ Ioo 0 (min εfam (1/Real.logb 2 (1/UF))),
      let R := forwardRadius rbg V0 ε
      let d := forwardDatum n rbg φbg V0 ε
      let J := Icc 0 R
      MemIntervalW4p 2 R d ∧
      (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j d J r)^2*r) J) ∧
      (ContDiffOn ℝ 3 d J ∧ ∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
        |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
        |iteratedDerivWithin 4 (fun W => φbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
          C*(1+|V|^(-(9/23:ℝ)))) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (rbg (Elem.uEps ε,0))) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
        (ENNReal.ofReal p) (volume.restrict J)))
    (ε : ℝ) (hε : ε ∈ Ioo 0 (min εfam (1/Real.logb 2 (1/UF))))
    (hueps : Elem.uEps ε ∈ Ioo uIn 0) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f) := by
  have hcut := Upg277.c3D1_forward_family_cutoff hUF hUF1 hε
  have hp : (Elem.uEps ε,V0) ∈ P51x289.exterior uIn V0 :=
    ⟨⟨hueps.1.le,hueps.2⟩,⟨hV0.le,le_rfl⟩⟩
  have hpos := hB0Rpos.2 _ hp
  have hR : 0 < forwardRadius rbg V0 ε :=
    hpos.2.2.trans_le (hpos.2.1.trans hpos.1)
  have hh := hH4Area ε hε
  exact c3D1_transport_classes hR hh.2.2.1.1 hh.2.2.1.2 hh.1.1 hh.2.2.2.2.2 hh.2.2.2.2.1

/-- Graph node C3-FWD/route-anchor (C3-FUTURE-CENTRE L466–467,502,527):
closed-triangle classical C3 regularity from the exact C3-D1 conclusion
and the complete maximal-C2 conclusion. Supplemental outputs of older
analytic helpers are not part of either named predecessor premise. -/
theorem c3Fwd_routeAnchor_of_exact_inputs {n : ℕ} (hn : 4 ≤ n) {Λ ε V0 : ℝ}
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : Λ < 0)
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (hC3D1 :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f)) →
    (hMaximalC2IsT :
      (∃ Ω0 r0 φ0 : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω0 r0 φ0) ∧
      ∀ (D0 : Set (ℝ × ℝ)) (Ω0 r0 φ0 : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D0 Ω0 r0 φ0 → D0 = domainOfDependence R) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  dsimp only
  intro hC3D1 hMaximalC2IsT
  have hD := hMaximalC2IsT.2 D Ω r φ hF
  rw [hD] at hF
  obtain ⟨K,hK,_⟩ := hC3D1.2
  obtain ⟨hd,hHol⟩ := CextO.areaHolder_of_modelGauge hF.1.1 hC3D1.1 hK
  have h3 := Cxt273.classicalContinuation Λ hΛ _ _ hd _
    (CextO.forwardHolderExponent_gt_half n) _ hHol Ω r φ hF.1
  exact c3Fwd_component_regularities h3

/-- Graph node C3-FWD/route-source (C3-FUTURE-CENTRE L466–467,502,527):
closed-triangle classical C3 regularity from the exact C3-D1 conclusion
and the complete maximal-C2 conclusion. Supplemental outputs of older
analytic helpers are not part of either named predecessor premise. -/
theorem c3Fwd_routeSource_of_exact_inputs {n : ℕ} (hn : 4 ≤ n) {Λ ε V0 : ℝ}
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : Λ < 0)
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (hC3D1 :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f)) →
    (hMaximalC2IsT :
      (∃ Ω0 r0 φ0 : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω0 r0 φ0) ∧
      ∀ (D0 : Set (ℝ × ℝ)) (Ω0 r0 φ0 : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D0 Ω0 r0 φ0 → D0 = domainOfDependence R) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  dsimp only
  intro hC3D1 hMaximalC2IsT
  have hD := hMaximalC2IsT.2 D Ω r φ hF
  rw [hD] at hF
  obtain ⟨K,hK,_⟩ := hC3D1.2
  obtain ⟨hd,hHol⟩ := CextO.areaHolder_of_modelGauge hF.1.1 hC3D1.1 hK
  obtain ⟨hα0,hα1,hY,_⟩ := CextO2.classicalContinuation_dataClass
    hF.1.1 (CextO.forwardHolderExponent_gt_half n) hd hHol
  obtain ⟨A,B,b0,b1,_,hUpg⟩ := Upg277.c3Upg Λ
    (min (forwardHolderExponent n) (3/4)) hΛ ⟨hα0,hα1⟩
  have hT : centreTriangle 0 (2*forwardRadius rbg V0 ε) =
      domainOfDependence (forwardRadius rbg V0 ε) := rfl
  have hv := CextO2.classicalContinuation_outgoingPositive hΛ.le hF.1
  have hreg := hUpg _ (2*forwardRadius rbg V0 ε) _ _ Ω r φ
    (by linarith only [hF.1.1]) le_rfl hF.1 hY (by rw [hT]) (by rwa [hT])
  rw [hT] at hreg
  exact ⟨hreg.1,hreg.2.1,hreg.2.2.1⟩

/-- Graph node C3-FWD (C3-FUTURE-CENTRE L466–467,502,527):
closed-triangle classical C3 regularity from the exact C3-D1 conclusion
and the complete maximal-C2 conclusion. Supplemental outputs of older
analytic helpers are not part of either named predecessor premise. -/
theorem c3Fwd_of_exact_inputs {n : ℕ} (hn : 4 ≤ n) {Λ ε V0 : ℝ}
    {rbg φbg Ω r φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hΛ : Λ < 0)
    (hF : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) D Ω r φ) :
    let R := forwardRadius rbg V0 ε
    let d := forwardDatum n rbg φbg V0 ε
    (hC3D1 :
    let f := fun v => d (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      (∀ ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0)),
        ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1))) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ (2*R)^(1/2:ℝ)*holderSemi α (2*R) (iteratedDerivWithin 3 f I) ∧
      (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemIntervalW4p p (2*R) f)) →
    (hMaximalC2IsT :
      (∃ Ω0 r0 φ0 : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R d (domainOfDependence R) Ω0 r0 φ0) ∧
      ∀ (D0 : Set (ℝ × ℝ)) (Ω0 r0 φ0 : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R d D0 Ω0 r0 φ0 → D0 = domainOfDependence R) →
    ContDiffOn ℝ 3 Ω (domainOfDependence R) ∧
    ContDiffOn ℝ 4 r (domainOfDependence R) ∧
    ContDiffOn ℝ 3 φ (domainOfDependence R) := by
  exact c3Fwd_routeAnchor_of_exact_inputs hn hΛ hF

end CriticalCollapse.C3Fwd
