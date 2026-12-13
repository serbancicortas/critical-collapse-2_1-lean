module

public import CriticalCollapse.Proofs.Prio7.PotentialBounds

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull

/-- Graph node RR-63-DC2 (RR-63D-C2 §3.4).
Recover the potential majorants directly from the outgoing gamma,
using the exact radius equation and the product formula for the lapse.
The loss is needed only on the derivative of gamma and on the second
outgoing radius jet. -/
theorem rr63Dc2_outgoingMetricPotential {D : Set (ℝ × ℝ)}
    {O r f : ℝ × ℝ → ℝ} {L ρ V X s theta BG BR W : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r f)
    (hv : ∀ q ∈ D, 0 < partialV D r q)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hρ : 0 < ρ) (hV : 0 < V) (hX : 1 ≤ X) (_htheta : 0 ≤ theta)
    (hBG : 0 ≤ BG) (hBR : 0 ≤ BR) (hW : 0 ≤ W)
    (hrel : ρ/3 ≤ r p) (hR : r p ≤ 3*ρ) (hsmall : ρ^2*X^s ≤ W)
    (hru : |partialU D r p| ≤ 1) (hrv : |partialV D r p| ≤ 1)
    (hrvv : |partialV D (partialV D r) p| ≤ BR/V*X^theta) :
    let g := fun q => O q/partialV D r q
    |g p| ≤ BG*X^s →
    |partialV D g p| ≤ BG/V*X^(s+theta) →
    let C := BG*(1+BR)
    let R := BR+3*|L| *C/2
    let B := |L| *C*W/4+9/4+9*R/4+9*R*W/4+27/2
    let P := fun q => (L/4)*O q-partialU D r q*partialV D r q/(4*(r q)^2)
    |P p| ≤ B/ρ^2 ∧ |partialV D P p| ≤ B/(ρ^2*V)*X^theta+B/ρ^3 := by
  intro g hg hgv C R B P
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hS : 0 ≤ X^s := Real.rpow_nonneg hX0.le _
  have hT : 0 ≤ X^theta := Real.rpow_nonneg hX0.le _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hgC : BG ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hBG hBR]
  have hrvvC : BR ≤ R := by dsimp [R]; exact le_add_of_nonneg_right (by positivity)
  have hprod : EqOn O (fun q => g q*partialV D r q) D := by
    intro q hq
    exact (div_mul_cancel₀ _ (hv q hq).ne').symm
  have hgReg : ContDiffOn ℝ 3 g D :=
    hs.2.2.1.div (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1)
      (fun q hq => (hv q hq).ne')
  have hLapse : |O p| ≤ C*X^s := by
    rw [hprod hp,abs_mul]
    exact ((mul_le_mul hg hrv (abs_nonneg _) (by positivity)).trans_eq (mul_one _)).trans
      (mul_le_mul_of_nonneg_right hgC hS)
  have hLapseV : |partialV D O p| ≤ C/V*X^s*X^theta := by
    rw [partialV_congr hprod hp,partialV_mul (hs.2.1 p hp)
      (hgReg.differentiableOn (by norm_num) p hp)
      ((contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1).differentiableOn (by norm_num) p hp)]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ (BG/V*X^(s+theta))*1+(BG*X^s)*(BR/V*X^theta) :=
        add_le_add (mul_le_mul hgv hrv (abs_nonneg _) (by positivity))
          (mul_le_mul hg hrvv (abs_nonneg _) (by positivity))
      _ = _ := by rw [Real.rpow_add hX0]; dsimp [C]; ring
  have hRuv : |partialU D (partialV D r) p| ≤ R*ρ*X^s := by
    have hid : partialU D (partialV D r) p = (L/2)*O p*r p := by
      linarith only [(hs.2.2.2.2.2.2 p hp).2.1]
    rw [hid,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (lt_of_lt_of_le (by linarith only [hρ]) hrel)]
    calc
      _ ≤ |L| /2*(C*X^s)*(3*ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLapse (by positivity)) hR ((lt_of_lt_of_le (by linarith only [hρ]) hrel).le) (by positivity)
      _ = (3*|L| *C/2)*ρ*X^s := by ring
      _ ≤ _ := by gcongr; dsimp [R]; exact le_add_of_nonneg_left hBR
  have hRvv : |partialV D (partialV D r) p| ≤ R/V*X^theta :=
    hrvv.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrvvC hV.le) hT)
  exact rr63Dc2_potentialBoundsOnDomain hs hp hpi hρ hrel hV hT hS hC hR0 hW
    hsmall hLapse hLapseV hru hrv hRuv hRvv

end CriticalCollapse.Prio7
