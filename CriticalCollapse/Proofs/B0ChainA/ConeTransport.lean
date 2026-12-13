module

public import CriticalCollapse.Proofs.B0ChainA.FiniteRigidity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph node B0-JET#transport-system:
the canonical actual jet on a source domain is computed on any locally equal
rectangle. The u-slice interval is allowed to be locally, rather than globally,
equal, preserving the one-sided derivative at the initial endpoint. -/
theorem jet_actual_local {D : Set (ℝ × ℝ)} {I : Set ℝ} {Q : Rectangle}
    {Λ : ℝ} {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ)
    {p : ℝ × ℝ} (hp : p ∈ Q.domain) (he : D =ᶠ[𝓝 p] Q.domain)
    (hI : Q.I =ᶠ[𝓝 p.1] I) :
    actualJetOn D I r l φ (fun _ => p) = jet Q Λ r l φ (fun _ => p) := by
  have ht : actualJetOn D I r l φ (fun _ => p) =
      actualJetOn D Q.I r l φ (fun _ => p) := by
    simp only [actualJetOn, ← derivWithin_congr_set hI]
  rw [ht, actualJetOn_eq he r l φ, actualJet_eq h hp]

/-- Graph node B0-JET#transport-system:
a u-transport derivative transfers from a local rectangle to the actual
source domain and u-slice interval using locality of frozen V partials. -/
theorem jet_transfer_slice {D : Set (ℝ × ℝ)} {I : Set ℝ} {Q : Rectangle}
    {u d : ℝ} {f : ℝ × ℝ → ℝ} (m : ℕ)
    (he : D =ᶠ[𝓝 (u,0)] Q.domain) (hI : Q.I =ᶠ[𝓝 u] I)
    (hd : HasDerivWithinAt (fun s => v Q m f (s,0)) d Q.I u) :
    HasDerivWithinAt (fun s => (partialV D)^[m] f (s,0)) d I u := by
  have hf := (pure_domain_eventually he m (EventuallyEq.rfl (f := f))).comp_tendsto
    (continuousAt_id.prodMk continuousAt_const)
  exact (hd.congr_set hI).congr_of_eventuallyEq
    (hf.filter_mono nhdsWithin_le_nhds) hf.self_of_nhds

/-- Graph node B0-JET#transport-system:
normalized form of the complete expanded finite transport system on a rectangle.
This statement uses the actual source jet and contains all ten derivatives. -/
theorem jet_transport_rect {Q : Rectangle} {Λ : ℝ} {r l φ : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r l φ) {u : ℝ} (hp : (u,0) ∈ Q.domain) :
    let J := jet Q Λ r l φ (fun s => (s,0))
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      HasDerivWithinAt (fun s => v Q m r (s,0)) (jetRhsR J Λ m u) Q.I u) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      HasDerivWithinAt (fun s => v Q m φ (s,0)) (jetRhsP J m u) Q.I u ∧
      HasDerivWithinAt (fun s => v Q m l (s,0)) (jetRhsL J Λ m u) Q.I u) := by
  obtain ⟨r1,r2,r3,r4,p1,p2,p3,l1,l2,l3⟩ := b0Jet_transport_expanded h hp
  dsimp only
  constructor
  · intro m hm1 hm4
    interval_cases m
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  · intro m hm1 hm3
    interval_cases m
    · exact ⟨p1,l1⟩
    · exact ⟨p2,l2⟩
    · exact ⟨p3,l3⟩

/-- Graph node B0-JET#transport-system:
full finite transport system and lower mixed identities on an actual domain,
from its local source solutions. No global rectangular shape or additional
top-order regularity is imposed. In particular this applies to the curved
Region II union C0minus domain by its landed local rectangles. -/
theorem jet_transport_local {D : Set (ℝ × ℝ)} {a Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ}
    (hlocal : ∀ u ∈ Ico a 0, ∃ Q : Rectangle,
      (u,0) ∈ Q.domain ∧ Inputs Q Λ r l φ ∧
      D =ᶠ[𝓝 (u,0)] Q.domain ∧ Q.I =ᶠ[𝓝 u] Ico a 0) :
    let J := actualJetOn D (Ico a 0) r l φ (fun u => (u,0))
    (∀ u ∈ Ico a 0, 0 < r (u,0)) ∧
    (∀ u ∈ Ico a 0,
      HasDerivWithinAt (fun s => r (s,0)) (J.rU u) (Ico a 0) u ∧
      HasDerivWithinAt (fun s => φ (s,0)) (J.phiU u) (Ico a 0) u) ∧
    (∀ u ∈ Ico a 0,
      J.rUV u = jetRhsR J Λ 1 u ∧ J.rUVV u = jetRhsR J Λ 2 u ∧
      J.phiUV u = jetRhsP J 1 u ∧ J.phiUVV u = jetRhsP J 2 u ∧
      J.OmV u = J.Om u * J.ellV u ∧
      J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
      J.OmVVV u = J.Om u * (J.ellVVV u +
        3 * J.ellVV u * J.ellV u + J.ellV u ^ 3)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ u ∈ Ico a 0,
      HasDerivWithinAt (fun s => (partialV D)^[m] r (s,0))
        (jetRhsR J Λ m u) (Ico a 0) u) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u ∈ Ico a 0,
      HasDerivWithinAt (fun s => (partialV D)^[m] φ (s,0))
        (jetRhsP J m u) (Ico a 0) u ∧
      HasDerivWithinAt (fun s => (partialV D)^[m] l (s,0))
        (jetRhsL J Λ m u) (Ico a 0) u) := by
  dsimp only
  have hpnt (u : ℝ) (hu : u ∈ Ico a 0) := hlocal u hu
  have hs (u : ℝ) (hu : u ∈ Ico a 0) :
      let J := actualJetOn D (Ico a 0) r l φ (fun s => (s,0))
      J.rUV u = jetRhsR J Λ 1 u ∧ J.rUVV u = jetRhsR J Λ 2 u ∧
      J.phiUV u = jetRhsP J 1 u ∧ J.phiUVV u = jetRhsP J 2 u ∧
      J.OmV u = J.Om u * J.ellV u ∧
      J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
      J.OmVVV u = J.Om u * (J.ellVVV u +
        3 * J.ellVV u * J.ellV u + J.ellV u ^ 3) := by
    obtain ⟨Q,hp,h,he,hI⟩ := hpnt u hu
    have hh := jet_sourceData_onRectangle h (fun _ => (u,0)) (u := u) hp
    rw [← jet_actual_local h hp he hI] at hh
    exact hh
  refine ⟨?_,?_,hs,?_,?_⟩
  · intro u hu
    obtain ⟨Q,hp,h,_,_⟩ := hpnt u hu
    exact h.r_pos _ hp
  · intro u hu
    obtain ⟨Q,hp,h,he,hI⟩ := hpnt u hu
    have hr := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((h.r_regular.differentiableOn (by norm_num)) (u,0) hp)
    have hφ := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((h.phi_regular.differentiableOn (by norm_num)) (u,0) hp)
    have hJ := jet_actual_local h hp he hI
    have hrU := congrArg (fun K : C0Jet => K.rU u) hJ
    have hpU := congrArg (fun K : C0Jet => K.phiU u) hJ
    change partialU D r (u,0) = partialU Q.domain r (u,0) at hrU
    change partialU D φ (u,0) = partialU Q.domain φ (u,0) at hpU
    change HasDerivWithinAt _ (partialU D r (u,0)) _ _ ∧
      HasDerivWithinAt _ (partialU D φ (u,0)) _ _
    rw [hrU,hpU]
    exact ⟨hr.congr_set hI,hφ.congr_set hI⟩
  · intro m hm1 hm4 u hu
    obtain ⟨Q,hp,h,he,hI⟩ := hpnt u hu
    have hd := (jet_transport_rect h hp).1 m hm1 hm4
    have hc : jetRhsR (actualJetOn D (Ico a 0) r l φ (fun s => (s,0))) Λ m u =
        jetRhsR (jet Q Λ r l φ (fun s => (s,0))) Λ m u := by
      change jetRhsR (actualJetOn D (Ico a 0) r l φ (fun _ => (u,0))) Λ m u =
        jetRhsR (jet Q Λ r l φ (fun _ => (u,0))) Λ m u
      rw [jet_actual_local h hp he hI]
    rw [hc]
    exact jet_transfer_slice m he hI hd
  · intro m hm1 hm3 u hu
    obtain ⟨Q,hp,h,he,hI⟩ := hpnt u hu
    obtain ⟨hdP,hdL⟩ := (jet_transport_rect h hp).2 m hm1 hm3
    have hcP : jetRhsP (actualJetOn D (Ico a 0) r l φ (fun s => (s,0))) m u =
        jetRhsP (jet Q Λ r l φ (fun s => (s,0))) m u := by
      change jetRhsP (actualJetOn D (Ico a 0) r l φ (fun _ => (u,0))) m u =
        jetRhsP (jet Q Λ r l φ (fun _ => (u,0))) m u
      rw [jet_actual_local h hp he hI]
    have hcL : jetRhsL (actualJetOn D (Ico a 0) r l φ (fun s => (s,0))) Λ m u =
        jetRhsL (jet Q Λ r l φ (fun s => (s,0))) Λ m u := by
      change jetRhsL (actualJetOn D (Ico a 0) r l φ (fun _ => (u,0))) Λ m u =
        jetRhsL (jet Q Λ r l φ (fun _ => (u,0))) Λ m u
      rw [jet_actual_local h hp he hI]
    rw [hcP,hcL]
    exact ⟨jet_transfer_slice m he hI hdP,jet_transfer_slice m he hI hdL⟩

end CriticalCollapse.B0ChainA
