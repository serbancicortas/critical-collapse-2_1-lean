module

public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
namespace CriticalCollapse.Upg277
open Set B0 B0.Hyp51

/-- Graph node H4-MIX, local rectangle form:
with precisely C3 scalar/C4 radius and the solved double-null equations,
the fourth mixed scalar derivative exists as a u-slice derivative and
has the printed six-term value. All lower jets are frozen within-domain
partials. No fourth scalar Frechet differentiability is assumed. -/
theorem h4Mix_slice_of_inputs {Q : Rectangle} {Λ : ℝ} {r ell φ : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell φ) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    HasDerivWithinAt (fun u => v Q 3 φ (u,p.2))
      (-(2*r p)⁻¹*(5*v Q 1 r p*v Q 2 (partialU Q.domain φ) p+
        4*v Q 2 r p*v Q 1 (partialU Q.domain φ) p+
        partialU Q.domain r p*v Q 3 φ p+
        2*v Q 1 (partialU Q.domain r) p*v Q 2 φ p+
        v Q 2 (partialU Q.domain r) p*v Q 1 φ p+
        v Q 3 r p*partialU Q.domain φ p)) Q.I p.1 := by
  have hG := G_regular h
  have he : EqOn (v Q 1 (partialU Q.domain φ)) (G Q r φ) Q.domain := by
    intro q hq
    exact (lower_mixed Q 1 (h.phi_regular.of_le (by norm_num)) hq).trans (h.scalar_eq hq)
  have he1 : v Q 2 (partialU Q.domain φ) p = v Q 1 (G Q r φ) p :=
    Calc.iterate_partialV_congr 1 he hp
  have hr2 : ContDiffOn ℝ 2 r Q.domain := h.r_regular.of_le (by norm_num)
  have hc : ContDiffOn ℝ 2 (fun q => 2*(r q*G Q r φ q)) Q.domain :=
    contDiffOn_const.mul (hr2.mul hG)
  have hj := v2_scale (2:ℝ) (v2_mul (v2_frozen Q hr2) (v2_frozen Q hG))
  have heq : EqOn (fun q => 2*(r q*G Q r φ q)) (fun q => -numerator Q r φ q) Q.domain := by
    intro q hq
    dsimp only [G]
    field_simp [(h.r_pos q hq).ne']
  have hn : V2 Q (fun q => 2*(r q*G Q r φ q))
      (fun q => -N1 Q r φ q) (fun q => -N2 Q r φ q) := by
    apply (v2_scale (-1:ℝ) (numerator_jet h)).congr
    · intro q hq
      simpa only [neg_one_mul] using heq hq
    · intro q _; ring
    · intro q _; ring
  have hh := ((v2_eq Q hc hj).2 hp).symm.trans ((v2_eq Q hc hn).2 hp)
  dsimp only at hh
  rw [← he1,← he hp] at hh
  dsimp only [N2] at hh
  have hvalue : v Q 2 (G Q r φ) p =
      -(2*r p)⁻¹*(5*v Q 1 r p*v Q 2 (partialU Q.domain φ) p+
        4*v Q 2 r p*v Q 1 (partialU Q.domain φ) p+
        partialU Q.domain r p*v Q 3 φ p+
        2*v Q 1 (partialU Q.domain r) p*v Q 2 φ p+
        v Q 2 (partialU Q.domain r) p*v Q 1 φ p+
        v Q 3 r p*partialU Q.domain φ p) := by
    field_simp [(h.r_pos p hp).ne']
    nlinarith only [hh]
  rw [← hvalue]
  exact (order45_exists h p hp).1

/-- Graph node H4-MIX: the actual frozen C3
solution on a local rectangle supplies all inputs of the slice formula.
The positive-radius premise is exactly the source off-centre condition. -/
theorem h4Mix_slice_of_solution {Q : Rectangle} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    HasDerivWithinAt (fun u => v Q 3 φ (u,p.2))
      (-(2*r p)⁻¹*(5*v Q 1 r p*v Q 2 (partialU Q.domain φ) p+
        4*v Q 2 r p*v Q 1 (partialU Q.domain φ) p+
        partialU Q.domain r p*v Q 3 φ p+
        2*v Q 1 (partialU Q.domain r) p*v Q 2 φ p+
        v Q 2 (partialU Q.domain r) p*v Q 1 φ p+
        v Q 3 r p*partialU Q.domain φ p)) Q.I p.1 :=
  h4Mix_slice_of_inputs (inputs_of_solution h hr) hp

end CriticalCollapse.Upg277
