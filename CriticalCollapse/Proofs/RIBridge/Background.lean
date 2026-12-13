module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundTransfer

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set B0x287

/-- Graph node P:region-i-epsilon-proposition (L2293, L2501–2503).
Two admissible backgrounds with different exterior widths and constants agree on the
entire paper domain whenever it is the negative triangle. -/
theorem regionI_backgroundAgreement {n : ℕ} {c Λ a V W A B : ℝ} (hΛ : Λ < 0)
    {Ω r φ ΩV rV φV Ω' r' φ' ΩW rW φW : ℝ × ℝ → ℝ}
    (hD : regionI c Λ a ∪ regionII c Λ a = B0.b0D a)
    (h : IsSection3to5Background n c Λ a V A Ω r φ ΩV rV φV)
    (h' : IsSection3to5Background n c Λ a W B Ω' r' φ' ΩW rW φW) :
    EqOn Ω Ω' (B0.b0D a) ∧ EqOn r r' (B0.b0D a) ∧ EqOn φ φ' (B0.b0D a) := by
  let D := B0.b0D a
  change regionI c Λ a ∪ regionII c Λ a = D at hD
  have sol : IsDoubleNullSolution 2 Λ D Ω r φ := hD ▸ h.1 2 le_rfl
  have sol' : IsDoubleNullSolution 2 Λ D Ω' r' φ' := hD ▸ h'.1 2 le_rfl
  have data : HasCenterData D (phiCenterLog c) Ω r φ := hD ▸ h.2.1
  have data' : HasCenterData D (phiCenterLog c) Ω' r' φ' := hD ▸ h'.2.1
  have pos {O R F : ℝ × ℝ → ℝ} (hC : HasCenterData D (phiCenterLog c) O R F)
      (q : ℝ × ℝ) (hq : q ∈ D) (hlt : q.1 < q.2) : 0 < R q := by
    obtain ⟨hR, hz⟩ := hC.1 q hq
    exact lt_of_le_of_ne hR (fun he => hlt.ne (hz.mp he.symm))
  have agree (p : ℝ × ℝ) (hp : p ∈ D) : Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
    have tri : CentreExt.centreTriangle p.1 p.2 ⊆ D :=
      fun q hq => ⟨hp.1.trans hq.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩
    have diag {O R F : ℝ × ℝ → ℝ} (hC : HasCenterData D (phiCenterLog c) O R F)
        (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
        R (t,t) = 0 ∧ partialV D R (t,t) = 1/2 ∧ O (t,t) = 1 ∧ F (t,t) = phiCenterLog c t := by
      have hm := tri (show (t,t) ∈ CentreExt.centreTriangle p.1 p.2 from ⟨ht.1, le_rfl, ht.2⟩)
      have hd := hC.2 (t,t) hm rfl
      exact ⟨(hC.1 _ hm).2.mpr rfl, hd.1, hd.2.2.2.2.1, hd.2.1⟩
    exact Gcc258.gtContC_compareAt hΛ sol sol' hp.2.1 tri tri
      (pos data) (pos data') (diag data) (diag data')
  exact ⟨fun p hp => (agree p hp).1, fun p hp => (agree p hp).2.1, fun p hp => (agree p hp).2.2⟩

end CriticalCollapse.RIBridge
