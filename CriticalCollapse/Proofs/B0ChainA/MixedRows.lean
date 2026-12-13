module

public import CriticalCollapse.Proofs.B0ChainA.JetGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph node B0-HYP51:
the canonical B0-WEIGHT mixed entries equal the source V-derivatives of UVf.
This includes the three top slice derivatives and all one-sided endpoints.
No C4 scalar/log-lapse or C5 radius regularity is assumed. -/
theorem hyp51_canonical_mixed {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {r l φ : ℝ × ℝ → ℝ}
    (h : ConeInputs n Λ uIn r l φ) :
    let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
    let J := actualJetOn D (Ico uIn 0) r l φ (fun u => (u,0))
    ∀ u ∈ Ico uIn 0,
      J.phiUVV u = partialV D (partialU D (partialV D φ)) (u,0) ∧
      J.phiUVVV u = (partialV D)^[2] (partialU D (partialV D φ)) (u,0) ∧
      J.ellUVV u = partialV D (partialU D (partialV D l)) (u,0) ∧
      J.ellUVVV u = (partialV D)^[2] (partialU D (partialV D l)) (u,0) ∧
      J.rUVV u = partialV D (partialU D (partialV D r)) (u,0) ∧
      J.rUVVV u = (partialV D)^[2] (partialU D (partialV D r)) (u,0) ∧
      J.rUVVVV u = (partialV D)^[3] (partialU D (partialV D r)) (u,0) := by
  dsimp only
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  intro u hu
  obtain ⟨Q,hp,hQ,he,hI⟩ := jet_background_local hn hΛ huIn h u hu
  have hJ := jet_actual_local hQ hp he hI
  have transfer (f H : ℝ × ℝ → ℝ)
      (hEq : EqOn (partialU Q.domain (partialV Q.domain f)) H Q.domain) (j : ℕ) :
      (partialV D)^[j] (partialU D (partialV D f)) (u,0) = v Q j H (u,0) := by
    have hUV := partial_domain_eventually he
      (pure_domain_eventually he 1 (EventuallyEq.rfl (f := f))) true
    simp only [Function.iterate_one,reg41Partial_true] at hUV
    have hT := (pure_domain_eventually he j hUV).self_of_nhds
    exact hT.trans (Calc.iterate_partialV_congr j hEq hp)
  have hP1 := transfer φ (G Q r φ) hQ.scalar_eq 1
  have hP2 := transfer φ (G Q r φ) hQ.scalar_eq 2
  have hL1 := transfer l (HL Q Λ l φ) hQ.lapse_eq 1
  have hL2 := transfer l (HL Q Λ l φ) hQ.lapse_eq 2
  have hR1 := transfer r (HR Λ l r) hQ.radius_eq 1
  have hR2 := transfer r (HR Λ l r) hQ.radius_eq 2
  have hR3 := transfer r (HR Λ l r) hQ.radius_eq 3
  have eP1 := congrArg (fun K : C0Jet => K.phiUVV u) hJ
  have eP2 := congrArg (fun K : C0Jet => K.phiUVVV u) hJ
  have eL1 := congrArg (fun K : C0Jet => K.ellUVV u) hJ
  have eL2 := congrArg (fun K : C0Jet => K.ellUVVV u) hJ
  have eR1 := congrArg (fun K : C0Jet => K.rUVV u) hJ
  have eR2 := congrArg (fun K : C0Jet => K.rUVVV u) hJ
  have eR3 := congrArg (fun K : C0Jet => K.rUVVVV u) hJ
  have hpLower : (jet Q Λ r l φ (fun _ => (u,0))).phiUVV u = v Q 1 (G Q r φ) (u,0) := by
    change v Q 2 (partialU Q.domain φ) (u,0) = _
    rw [lower_mixed Q 2 hQ.phi_regular hp]
    exact mixed_frozen Q (by omega : 1 ≤ 2) hQ.phi_regular (G_regular hQ) hQ.scalar_eq 1 (by omega) hp
  have hrLower : (jet Q Λ r l φ (fun _ => (u,0))).rUVV u = v Q 1 (HR Λ l r) (u,0) := by
    change v Q 2 (partialU Q.domain r) (u,0) = _
    rw [lower_mixed Q 2 (hQ.r_regular.of_le (by norm_num)) hp]
    exact mixed_frozen Q (by omega : 1 ≤ 3) hQ.r_regular (HR_regular hQ) hQ.radius_eq 1 (by omega) hp
  exact ⟨(eP1.trans hpLower).trans hP1.symm,eP2.trans hP2.symm,eL1.trans hL1.symm,eL2.trans hL2.symm,
    (eR1.trans hrLower).trans hR1.symm,eR2.trans hR2.symm,eR3.trans hR3.symm⟩

end CriticalCollapse.B0ChainA
