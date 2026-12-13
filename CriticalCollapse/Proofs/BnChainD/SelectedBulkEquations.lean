module

public import CriticalCollapse.Proofs.BnChainC.Transport
public import CriticalCollapse.Proofs.BnChainC.HigherCentreLapse
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set GGGou2

/-- Graph node BNC09-07. The radius slope
decreases in the incoming direction, and the two incoming second
derivatives satisfy the closed-bulk transport equations in the
original within-domain derivatives. -/
theorem bnc0907_bulk_transport_identities
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < r p) :
    let ω := fun q => Real.log (Ω q)
    let G := -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p)/(2*r p)
    partialU D (partialV D r) p ≤ 0 ∧
    partialV D (partialU D (partialU D φ)) p =
      -(partialV D r p/(2*r p))*partialU D (partialU D φ) p -
      (3*partialU D r p*G + partialU D (partialU D r) p*partialV D φ p +
        partialU D (partialV D r) p*partialU D φ p)/(2*r p) ∧
    partialV D (partialU D (partialU D ω)) p =
      -(partialU D (partialU D φ) p*partialV D φ p + partialU D φ p*G) +
        Λ/2*partialU D Ω p := by
  intro ω G
  have hEq := hs.2.2.2.2.2.2 p hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have ruv := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hΛ hΩ.le) hr.le
  have hG : partialU D (partialV D φ) p = G := by
    dsimp [G]
    apply (eq_div_iff (mul_ne_zero (by norm_num) hr.ne')).mpr
    calc
      _ = 2*r p*partialU D (partialV D φ) p := by ring
      _ = _ := hEq.1.trans (by ring)
  have comm {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
      partialV D (partialU D (partialU D f)) p =
        partialU D (partialU D (partialV D f)) p := by
    simpa [wordPartial,Function.iterate_succ_apply] using
      wordPartial_eq_canonical hs.2.1 hcl [false,true,true] hf (by decide) hp
  have hw : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  refine ⟨by linarith [hEq.2.1],?_,?_⟩
  · rw [comm hs.2.2.2.2.1,BnChainC.bnc08_scalar_transport_identity hs hp hr.ne',hG]
    ring
  · rw [comm hw,BnChainC.bnc08_lapse_uuv hs hp,hG]

end CriticalCollapse.BnChainD
