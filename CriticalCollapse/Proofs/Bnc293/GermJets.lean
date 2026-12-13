module

public import CriticalCollapse.Proofs.Bnc293.LineJets
public import CriticalCollapse.Proofs.Bnc293.LapseAgreement

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- The actual centre-jet table of a smooth source solution on a physical
centre domain (arXiv v1 L.908–914). Every
recursion field is supplied by the landed recursion theorem. -/
noncomputable def centreJetSystemOfDomain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations D I Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r D) (hW : ContDiffOn ℝ ∞ W D)
    (hφ : ContDiffOn ℝ ∞ φ D) : JetSystem where
  Λ := Λ
  I := I
  F := F
  unique_interval := hd.unique_interval
  datum_smooth := by
    have hc := hφ.comp (contDiffOn_const.prodMk contDiffOn_id) hd.centre_mem
    exact hc.congr (fun t ht => (h.centre_data t ht).2.2.2.2.1.symm)
  R := centreJet D r
  W := centreJet D W
  P := centreJet D φ
  radius_zero := fun t ht => (h.centre_data t ht).1
  radius_one := fun t ht => by
    simpa only [centreJet, Function.iterate_one] using (h.centre_data t ht).2.1
  lapse_zero := fun t ht => (h.centre_data t ht).2.2.1
  lapse_one := fun t ht => by
    simpa only [centreJet, Function.iterate_one] using (h.centre_data t ht).2.2.2.1
  scalar_zero := fun t ht => (h.centre_data t ht).2.2.2.2.1
  scalar_one := fun t ht => by
    simpa only [centreJet, Function.iterate_one] using (h.centre_data t ht).2.2.2.2.2
  radius_rec := fun l => (locexJet_smooth_domain hd h hr hW hφ l).1
  lapse_rec := fun l => (locexJet_smooth_domain hd h hr hW hφ l).2.1
  scalar_rec := fun l => (locexJet_smooth_domain hd h hr hW hφ l).2.2

/-- Graph node BN-06: for two actual
smooth centre germs with rescaled data, their cone scalar jets scale through
order five. The domains and all derivatives are physical and within-domain. -/
theorem bn06_germ_scalar_scaling {D₀ D₁ : Set (ℝ × ℝ)} {I J : Set ℝ}
    (hd₀ : JetDomain D₀ I) (hd₁ : JetDomain D₁ I) (hJ : UniqueDiffOn ℝ J)
    {Λ q : ℝ} {r₀ W₀ φ₀ r₁ W₁ φ₁ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h₀ : CentreJetEquations D₀ I Λ r₀ W₀ φ₀ F)
    (h₁ : CentreJetEquations D₁ I Λ r₁ W₁ φ₁ (fun t => q * F t))
    (hr₀ : ContDiffOn ℝ ∞ r₀ D₀) (hW₀ : ContDiffOn ℝ ∞ W₀ D₀)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀)
    (hr₁ : ContDiffOn ℝ ∞ r₁ D₁) (hW₁ : ContDiffOn ℝ ∞ W₁ D₁)
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ D₁)
    {c : ℝ} (hcI : c ∈ I) (hcJ : c ∈ J)
    (hm₀ : MapsTo (outgoingPhysicalLine c) J D₀)
    (hm₁ : MapsTo (outgoingPhysicalLine c) J D₁) :
    ∀ j ≤ 5,
      iteratedDerivWithin j (fun v => φ₁ (outgoingPhysicalLine c v)) J c =
        q * iteratedDerivWithin j (fun v => φ₀ (outgoingPhysicalLine c v)) J c := by
  let s₀ := centreJetSystemOfDomain hd₀ h₀ hr₀ hW₀ hφ₀
  let s₁ := centreJetSystemOfDomain hd₁ h₁ hr₁ hW₁ hφ₁
  intro j hj
  rw [bn06_coneJet_eq_centreJet hd₁.unique_diff hd₁.dense_interior hd₁.unique_interval
    hJ hd₁.centre_mem hcI hcJ hm₁ j (hφ₁.of_le (by simp)),
    bn06_coneJet_eq_centreJet hd₀.unique_diff hd₀.dense_interior hd₀.unique_interval
    hJ hd₀.centre_mem hcI hcJ hm₀ j (hφ₀.of_le (by simp))]
  exact bn06_scalar_outgoing_scaling s₀ s₁ q rfl rfl (fun _ _ => rfl) j hj c hcI

/-- Graph node BN-06: radius cone jets
through order four are identical for every two smooth centre germs. -/
theorem bn06_germ_radius_agreement {D₀ D₁ : Set (ℝ × ℝ)} {I J : Set ℝ}
    (hd₀ : JetDomain D₀ I) (hd₁ : JetDomain D₁ I) (hJ : UniqueDiffOn ℝ J)
    {Λ : ℝ} {r₀ W₀ φ₀ r₁ W₁ φ₁ : ℝ × ℝ → ℝ} {F₀ F₁ : ℝ → ℝ}
    (h₀ : CentreJetEquations D₀ I Λ r₀ W₀ φ₀ F₀)
    (h₁ : CentreJetEquations D₁ I Λ r₁ W₁ φ₁ F₁)
    (hr₀ : ContDiffOn ℝ ∞ r₀ D₀) (hW₀ : ContDiffOn ℝ ∞ W₀ D₀)
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀)
    (hr₁ : ContDiffOn ℝ ∞ r₁ D₁) (hW₁ : ContDiffOn ℝ ∞ W₁ D₁)
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ D₁)
    {c : ℝ} (hcI : c ∈ I) (hcJ : c ∈ J)
    (hm₀ : MapsTo (outgoingPhysicalLine c) J D₀)
    (hm₁ : MapsTo (outgoingPhysicalLine c) J D₁) :
    ∀ j ≤ 4,
      iteratedDerivWithin j (fun v => r₁ (outgoingPhysicalLine c v)) J c =
        iteratedDerivWithin j (fun v => r₀ (outgoingPhysicalLine c v)) J c := by
  let s₀ := centreJetSystemOfDomain hd₀ h₀ hr₀ hW₀ hφ₀
  let s₁ := centreJetSystemOfDomain hd₁ h₁ hr₁ hW₁ hφ₁
  intro j hj
  rw [bn06_coneJet_eq_centreJet hd₁.unique_diff hd₁.dense_interior hd₁.unique_interval
    hJ hd₁.centre_mem hcI hcJ hm₁ j (hr₁.of_le (by simp)),
    bn06_coneJet_eq_centreJet hd₀.unique_diff hd₀.dense_interior hd₀.unique_interval
    hJ hd₀.centre_mem hcI hcJ hm₀ j (hr₀.of_le (by simp))]
  exact bn06_radius_outgoing_agreement s₀ s₁ rfl rfl j hj c hcI

end CriticalCollapse.Bnc293
