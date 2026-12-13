module

public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- Graph node EXT-BOOT, difference-system helper (EXTE-CLOSE L86–99):
the exact radius wave difference at the same coordinate label. Separate
within-domain derivatives are retained for the two solutions. -/
theorem exterior_radius_difference {D E : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ D Ω r φ)
    (he : IsDoubleNullSolution 2 Λ E Ωε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpe : p ∈ E) :
    2*(partialU E (partialV E rε) p-partialU D (partialV D r) p) =
      Λ*(Ωε p*(rε p-r p)+r p*(Ωε p-Ω p)) := by
  linear_combination (he.2.2.2.2.2.2 p hpe).2.1-(h.2.2.2.2.2.2 p hp).2.1

/-- Graph nodes EXT-BOOT / EXT-D2, difference-system helper
(EXTE-CLOSE L86–99; corrected review C2): the anomalous scalar term
in the logarithmic lapse equation has the positive sign. -/
theorem exterior_lapse_difference {D E : Set (ℝ × ℝ)} {Λ ε : ℝ}
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ D Ω r φ)
    (he : IsDoubleNullSolution 2 Λ E Ωε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpe : p ∈ E) :
    2*(partialU E (partialV E (fun q => Real.log (Ωε q))) p-
      partialU D (partialV D (fun q => Real.log (Ω q))) p) =
      -2*(partialU E φε p*(partialV E φε p-(1-ε)*partialV D φ p)+
        (1-ε)*(partialU E φε p-(1-ε)*partialU D φ p)*partialV D φ p)+
      2*ε*(2-ε)*partialU D φ p*partialV D φ p+Λ*(Ωε p-Ω p) := by
  linear_combination (he.2.2.2.2.2.2 p hpe).2.2.1-(h.2.2.2.2.2.2 p hp).2.2.1

/-- Graph node EXT-D2, Ray-V helper (EXTE-CLOSE L239–260;
corrected review C2): the exact six-term outgoing second radius
difference, with the positive epsilon correction and same-label pairing. -/
theorem exterior_ray_difference {D E : Set (ℝ × ℝ)} {Λ ε : ℝ}
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ D Ω r φ)
    (he : IsDoubleNullSolution 2 Λ E Ωε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpe : p ∈ E) :
    partialV E (partialV E rε) p-partialV D (partialV D r) p =
      partialV E (fun q => Real.log (Ωε q)) p*(partialV E rε p-partialV D r p)+
      (partialV E (fun q => Real.log (Ωε q)) p-partialV D (fun q => Real.log (Ω q)) p)*partialV D r p-
      (rε p-r p)*(partialV E φε p)^2-
      r p*(partialV E φε p+(1-ε)*partialV D φ p)*
        (partialV E φε p-(1-ε)*partialV D φ p)+
      ε*(2-ε)*r p*(partialV D φ p)^2 := by
  have H := (BPIds2.gt04_constraints_of_ray h.2.1 (h.2.2.2.1.of_le (by norm_num))
    (h.2.2.1.of_le (by norm_num)) hp (h.2.2.2.2.2.1 p hp)
    (h.2.2.2.2.2.2 p hp).2.2.2.1 (h.2.2.2.2.2.2 p hp).2.2.2.2).2
  have He := (BPIds2.gt04_constraints_of_ray he.2.1 (he.2.2.2.1.of_le (by norm_num))
    (he.2.2.1.of_le (by norm_num)) hpe (he.2.2.2.2.2.1 p hpe)
    (he.2.2.2.2.2.2 p hpe).2.2.2.1 (he.2.2.2.2.2.2 p hpe).2.2.2.2).2
  dsimp only [GT03.constraintV] at H He
  linear_combination He-H

end CriticalCollapse.Remainder
