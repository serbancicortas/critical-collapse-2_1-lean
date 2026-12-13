module

public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set DoubleNull

/-- Auxiliary identity for RII-R3 (RII-MAIN-GAPS §7.3): differentiate the
radius wave equation in u, using the frozen within-domain derivatives. -/
theorem radius_uuv {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D r)) p =
      (Λ / 2) * Ω2 p * (r p * partialU D (fun q => Real.log (Ω2 q)) p +
        partialU D r p) := by
  have he : EqOn (partialU D (partialV D r)) (fun q => (Λ / 2) * (Ω2 q * r q)) D := by
    intro q hq
    have hw := (h.2.2.2.2.2.2 q hq).2.1
    dsimp only
    linarith
  have hdΩ := h.2.2.1.differentiableOn (by norm_num) p hp
  have hdr := h.2.2.2.1.differentiableOn (by norm_num) p hp
  have hd := (hdΩ.hasFDerivWithinAt.mul hdr.hasFDerivWithinAt).const_mul (Λ / 2)
  change HasFDerivWithinAt (fun q => (Λ / 2) * (Ω2 q * r q)) _ D p at hd
  rw [partialU_congr he hp, partialU_eq_of_hasFDerivWithinAt hd (h.2.1 p hp)]
  rw [GT03.partialU_log (h.2.1 p hp) hdΩ (h.2.2.2.2.2.1 p hp).ne']
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [partialU]
  field_simp [(h.2.2.2.2.2.1 p hp).ne']
  ring

/-- Auxiliary identity for RII-R3 (RII-MAIN-GAPS §7.3): the V derivative
of the radius wave source, before commuting it into the source ordering. -/
theorem radius_vuv {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialV D r)) p =
      (Λ / 2) * Ω2 p * (r p * partialV D (fun q => Real.log (Ω2 q)) p +
        partialV D r p) := by
  have he : EqOn (partialU D (partialV D r)) (fun q => (Λ / 2) * (Ω2 q * r q)) D := by
    intro q hq
    have hw := (h.2.2.2.2.2.2 q hq).2.1
    dsimp only
    linarith
  have hdΩ := h.2.2.1.differentiableOn (by norm_num) p hp
  have hdr := h.2.2.2.1.differentiableOn (by norm_num) p hp
  have hd := (hdΩ.hasFDerivWithinAt.mul hdr.hasFDerivWithinAt).const_mul (Λ / 2)
  change HasFDerivWithinAt (fun q => (Λ / 2) * (Ω2 q * r q)) _ D p at hd
  rw [partialV_congr he hp, partialV_eq_of_hasFDerivWithinAt hd (h.2.1 p hp)]
  rw [GT03.partialV_log (h.2.1 p hp) hdΩ (h.2.2.2.2.2.1 p hp).ne']
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [partialV]
  field_simp [(h.2.2.2.2.2.1 p hp).ne']
  ring

/-- Auxiliary identity for RII-R3 (arXiv v1 L.1826–1827): the canonical
uVV ordering agrees with the differentiated radius wave source, including
one-sided points accumulated by the interior. -/
theorem radius_uvv {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D r)) p =
      (Λ / 2) * Ω2 p * (r p * partialV D (fun q => Real.log (Ω2 q)) p +
        partialV D r p) := by
  have hr3 : ContDiffOn ℝ 3 r D := h.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 h.2.1
  rw [partialU_partialV_comm hrv h.2.1 hp hpi]
  exact radius_vuv h hp

/-- Auxiliary identity for #r-third-derivatives (arXiv v1 L.1829–1833):
differentiate the Raychaudhuri equation once in the actual within-domain
V direction. This is the complete polynomial, before any size estimates. -/
theorem radius_vvv {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    let l := fun q => Real.log (Ω2 q)
    partialV D (partialV D (partialV D r)) p =
      partialV D (partialV D l) p * partialV D r p +
      partialV D l p * partialV D (partialV D r) p -
      partialV D r p * (partialV D φ p) ^ 2 -
      2 * r p * partialV D φ p * partialV D (partialV D φ) p := by
  let l := fun q => Real.log (Ω2 q)
  have hl : ContDiffOn ℝ 3 l D :=
    h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')
  have hr3 : ContDiffOn ℝ 3 r D := h.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 h.2.1
  have hlv : ContDiffOn ℝ 2 (partialV D l) D := contDiffOn_partialV hl h.2.1
  have hpv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV h.2.2.2.2.1 h.2.1
  have dr := hr3.differentiableOn (by norm_num) p hp
  have drv := hrv.differentiableOn (by norm_num) p hp
  have dlv := hlv.differentiableOn (by norm_num) p hp
  have dpv := hpv.differentiableOn (by norm_num) p hp
  have he : EqOn (partialV D (partialV D r))
      (fun q => partialV D l q * partialV D r q - r q * (partialV D φ q) ^ 2) D :=
    fun q hq => (GtMisc.gt22_pureRadius_equations h hq).2
  dsimp only
  rw [partialV_congr he hp,
    partialV_sub (f := fun q => partialV D l q * partialV D r q)
      (g := fun q => r q * (partialV D φ q) ^ 2)
      (h.2.1 p hp) (dlv.mul drv) (dr.mul (dpv.pow 2)),
    partialV_mul (h.2.1 p hp) dlv drv,
    partialV_mul (f := r) (g := fun q => (partialV D φ q) ^ 2)
      (h.2.1 p hp) dr (dpv.pow 2), partialV_sq (h.2.1 p hp) dpv]
  ring

end CriticalCollapse.RiiOwnerC
