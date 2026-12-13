module

public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51

/-- Graph node B0-JET#transport-system,
local one-sided transport on either source side: all scalar/log-lapse jets
through order three and radius jets through order four have the stated
u-slice derivatives. The top orders use the landed Schwarz argument,
without assuming C4 scalar or C5 radius regularity. -/
theorem b0Jet_transport_onRectangle {Q : Rectangle} {Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ p ∈ Q.domain,
      HasDerivWithinAt (fun u => (partialV Q.domain)^[m] φ (u,p.2))
        ((partialV Q.domain)^[m-1] (G Q r φ) p) Q.I p.1 ∧
      HasDerivWithinAt (fun u => (partialV Q.domain)^[m] l (u,p.2))
        ((partialV Q.domain)^[m-1] (HL Q Λ l φ) p) Q.I p.1) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 4 → ∀ p ∈ Q.domain,
      HasDerivWithinAt (fun u => (partialV Q.domain)^[m] r (u,p.2))
        ((partialV Q.domain)^[m-1] (HR Λ l r) p) Q.I p.1) ∧
    (∀ m : ℕ, m ≤ 2 → ContinuousOn ((partialV Q.domain)^[m] (G Q r φ)) Q.domain ∧
      ContinuousOn ((partialV Q.domain)^[m] (HL Q Λ l φ)) Q.domain) ∧
    (∀ m : ℕ, m ≤ 3 → ContinuousOn ((partialV Q.domain)^[m] (HR Λ l r)) Q.domain) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm1 hm3 p hp
    have hm : m-1+1 = m := Nat.sub_add_cancel hm1
    constructor
    · simpa only [hm, v] using
        mixed_exists Q (by norm_num : 1 ≤ 2) h.phi_regular (G_regular h)
          h.scalar_eq (m-1) (by omega) p hp
    · simpa only [hm, v] using
        mixed_exists Q (by norm_num : 1 ≤ 2) h.ell_regular (HL_regular h)
          h.lapse_eq (m-1) (by omega) p hp
  · intro m hm1 hm4 p hp
    have hm : m-1+1 = m := Nat.sub_add_cancel hm1
    simpa only [hm, v] using
      mixed_exists Q (by norm_num : 1 ≤ 3) h.r_regular (HR_regular h)
        h.radius_eq (m-1) (by omega) p hp
  · intro m hm
    exact ⟨(Calc.contDiffOn_iterate_partialV Q.unique m 0
        ((G_regular h).of_le (by norm_cast; omega))).continuousOn,
      (Calc.contDiffOn_iterate_partialV Q.unique m 0
        ((HL_regular h).of_le (by norm_cast; omega))).continuousOn⟩
  · intro m hm
    exact (Calc.contDiffOn_iterate_partialV Q.unique m 0
      ((HR_regular h).of_le (by norm_cast; omega))).continuousOn

end CriticalCollapse.B0ChainA
