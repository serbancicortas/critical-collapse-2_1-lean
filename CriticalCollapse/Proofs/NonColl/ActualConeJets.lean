module

public import CriticalCollapse.Proofs.NonColl.DirectionalJets
public import CriticalCollapse.Proofs.LocexJet2.DomainAssembly

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocexJet2 LocexLean
open scoped ContDiff

/-- The actual radial/time centre-jet system of a smooth centre solution
on a regular physical half-domain, BRANCH-NEGATIVE section 3.4 and
LOCEX-CLOSE L.199–215. Each recurrence is supplied by the landed
within-domain equation theorem. This is the source jet sequence, not
a bundle of the desired compatibility conclusions. -/
noncomputable def cornerJetSystem
    {D : Set (ℝ × ℝ)} {I : Set ℝ} (hd : JetDomain D I)
    {Λ : ℝ} {r Ω φ : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (h : LocexJet2.CentreJetEquations D I Λ r Ω φ a)
    (hr : ContDiffOn ℝ ∞ r D) (hΩ : ContDiffOn ℝ ∞ Ω D)
    (hφ : ContDiffOn ℝ ∞ φ D) : JetSystem where
  Λ := Λ
  I := I
  F := a
  unique_interval := hd.unique_interval
  datum_smooth := by
    have hc : ContDiffOn ℝ ∞ (fun t : ℝ => ((0:ℝ),t)) I :=
      contDiffOn_const.prodMk contDiffOn_id
    exact (hφ.comp hc hd.centre_mem).congr
      (fun t ht => (h.centre_data t ht).2.2.2.2.1.symm)
  R := centreJet D r
  W := centreJet D Ω
  P := centreJet D φ
  radius_zero := fun t ht => (h.centre_data t ht).1
  radius_one := fun t ht => (h.centre_data t ht).2.1
  lapse_zero := fun t ht => (h.centre_data t ht).2.2.1
  lapse_one := fun t ht => (h.centre_data t ht).2.2.2.1
  scalar_zero := fun t ht => (h.centre_data t ht).2.2.2.2.1
  scalar_one := fun t ht => (h.centre_data t ht).2.2.2.2.2
  radius_rec := fun l => (locexJet_smooth_domain hd h hr hΩ hφ l).1
  lapse_rec := fun l => (locexJet_smooth_domain hd h hr hΩ hφ l).2.1
  scalar_rec := fun l => (locexJet_smooth_domain hd h hr hΩ hφ l).2.2

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(i),(ii),(iv), BRANCH-NEGATIVE section 3.4): the prescribed cone
functions (r_bg,(1-epsilon)*phi_bg) have the actual one-sided outgoing
jets of the rescaled smooth centre reference through orders four and
five, respectively. The actual fifth-radius jets have the printed
strictly positive mismatch. Both systems are constructed from their
equations; no jet table, binomial conversion, or compatibility premise
is imposed. Identifying the physical background/reference domains and
the lapse and mixed-jet clauses remains separate. -/
theorem nonCollapsingDataDefinition_actualConeJets
    {D E : Set (ℝ × ℝ)} {I J : Set ℝ}
    (hd : JetDomain D I) (he : JetDomain E I)
    {Λ c ε t : ℝ} {r Ω φ R O Φ : ℝ × ℝ → ℝ}
    (hs : LocexJet2.CentreJetEquations D I Λ r Ω φ (phiCenterLog c))
    (hsε : LocexJet2.CentreJetEquations E I Λ R O Φ
      (fun s => (1-ε)*phiCenterLog c s))
    (hr : ContDiffOn ℝ ∞ r D) (hΩ : ContDiffOn ℝ ∞ Ω D)
    (hφ : ContDiffOn ℝ ∞ φ D)
    (hR : ContDiffOn ℝ ∞ R E) (hO : ContDiffOn ℝ ∞ O E)
    (hΦ : ContDiffOn ℝ ∞ Φ E)
    (hJ : UniqueDiffOn ℝ J) (hvertex : (0:ℝ) ∈ J)
    (hcone : MapsTo (fun h : ℝ => (h/2,t+h/2)) J D)
    (hconeε : MapsTo (fun h : ℝ => (h/2,t+h/2)) J E)
    (ht : t ∈ I) (ht0 : t < 0) (hΛ : Λ < 0) (hc : c ≠ 0)
    (hε : 0 < ε) (hε2 : ε < 2) :
    (∀ j ≤ 5,
      iteratedDerivWithin j (fun h : ℝ => (1-ε)*φ (h/2,t+h/2)) J 0 =
        iteratedDerivWithin j (fun h : ℝ => Φ (h/2,t+h/2)) J 0) ∧
    (∀ j ≤ 4,
      iteratedDerivWithin j (fun h : ℝ => r (h/2,t+h/2)) J 0 =
        iteratedDerivWithin j (fun h : ℝ => R (h/2,t+h/2)) J 0) ∧
    (iteratedDerivWithin 5 (fun h : ℝ => r (h/2,t+h/2)) J 0 -
      iteratedDerivWithin 5 (fun h : ℝ => R (h/2,t+h/2)) J 0 =
        (3*|Λ|/16)*ε*(2-ε)*c^2/t^2) ∧
    (iteratedDerivWithin 5 (fun h : ℝ => r (h/2,t+h/2)) J 0 ≠
      iteratedDerivWithin 5 (fun h : ℝ => R (h/2,t+h/2)) J 0) := by
  let s := cornerJetSystem hd hs hr hΩ hφ
  let e := cornerJetSystem he hsε hR hO hΦ
  have hmatch := nonCollapsingDataDefinition_scaledOutgoingJets s e (1-ε) rfl rfl rfl
  have hmismatch := nonCollapsingDataDefinition_outgoingRadiusMismatch s e
    rfl rfl rfl rfl ht ht0 hΛ hc hε hε2
  have hBg (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D) (j : ℕ) :=
    nonCollapsingData_outgoingTraceJets hd.unique_diff hd.dense_interior
      hd.unique_interval hJ hd.centre_mem ht hvertex hcone j (hf.of_le (by simp))
  have hRef (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f E) (j : ℕ) :=
    nonCollapsingData_outgoingTraceJets he.unique_diff he.dense_interior
      he.unique_interval hJ he.centre_mem ht hvertex hconeε j (hf.of_le (by simp))
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [iteratedDerivWithin_const_mul_field,hBg φ hφ j,hRef Φ hΦ j]
    exact (hmatch.1 j hj t ht).symm
  · intro j hj
    rw [hBg r hr j,hRef R hR j]
    exact (hmatch.2 j hj t ht).symm
  · rw [hBg r hr 5,hRef R hR 5]
    exact hmismatch.1
  · rw [hBg r hr 5,hRef R hR 5]
    exact hmismatch.2

end CriticalCollapse.NonColl
