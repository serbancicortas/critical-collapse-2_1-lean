module

public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity
public import CriticalCollapse.Proofs.Ria279.LapseRestriction

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-C3R, equation (2.3.1) (RI-GAPS-B L191–205):
the actual radius third derivative equals all five source cancellation
groups after subtracting the exact Garfinkle Ray equation. -/
theorem ribC3r_sourceIdentity {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) :
    let f := fun q => φ q-phi c q
    let L := partialV D (fun q => Real.log (Ω q))
    let LG := partialV D (fun q => Real.log (lapse c q))
    let A := partialV D f p
    let B := partialV D (partialV D f) p
    let a := partialV D φ p
    let b := partialV D (partialV D φ) p
    let g := partialV D (phi c) p
    partialV D (partialV D (partialV D r)) p =
      -((partialV D r p-1/2)*a^2+(1/2)*A*(2*g+A))-
      2*((r p-radius p)*a*b+radius p*(A*b+g*B))+
      partialV D (partialV D r) p*L p+(partialV D r p-1/2)*partialV D L p+
      (1/2)*(partialV D L p-partialV D LG p) := by
  intro f L LG A B a b g
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hrv : EqOn (partialV D radius) (fun _ => (1/2:ℝ)) D := by
    intro q hq
    rw [Model2.partialV_subset hD0 hs.2.1 hq
      ((garfExact_solution c 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) q (hD0 hq))]
    exact ((garfExact_radius_jet q).partials (hD0 hq)).2
  have hrvv : EqOn (partialV D (partialV D radius)) (fun _ => (0:ℝ)) D := by
    intro q hq
    rw [partialV_congr hrv hq]
    exact partialV_eq_of_hasFDerivWithinAt (hasFDerivWithinAt_const _ _ _) (hs.2.1 q hq)
  have hr3 : partialV D (partialV D (partialV D radius)) p = 0 := by
    rw [partialV_congr hrvv hp]
    exact partialV_eq_of_hasFDerivWithinAt (hasFDerivWithinAt_const _ _ _) (hs.2.1 p hp)
  have hgar := ribC3r_rayDerivative hG hp
  dsimp only at hgar
  rw [hr3,hrv hp,hrvv hp] at hgar
  have ha : A = a-g := partialV_sub (hs.2.1 p hp)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp)
    (hG.2.2.2.2.1.differentiableOn (by norm_num) p hp)
  have hb : B = b-partialV D (partialV D (phi c)) p :=
    ribLapse2_second_sub hs.2.1 hs.2.2.2.2.1 hG.2.2.2.2.1 hp
  exact ribC3r_subtraction_algebra rfl rfl ha hb (ribC3r_rayDerivative hs hp)
    (by dsimp only [g,LG]; nlinarith only [hgar])

end CriticalCollapse.Ria279
