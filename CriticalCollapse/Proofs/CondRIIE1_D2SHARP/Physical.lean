module

public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Charts
public import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Coefficient
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem O2Chain RiiEps MiscBGB

/-- Convert the physical v-weight in the corrected background jet to the common
outgoing label. -/
theorem d2sharp_angular_weight {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (_hv : v < 0) :
    |v|^(-(3/2 : ℝ)) = |b0Vchart n v|^(-3*(n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold b0Vchart
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg v)]
  congr 1
  field_simp

/-- The cap for the cubic source follows from the mixed lapse denominator. -/
theorem d2sharp_capped_gamma {s Y a B γ : ℝ}
    (hs : 0 < s) (hY : 0 < Y) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hΓ : γ ≤ B*s^a/(s^(a+2)+Y)) :
    |γ| *s^2 ≤ B*min 1 (s^(a+2)/Y) := by
  let X := s^(a+2)
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hXY := add_pos hX hY
  have hmain : γ*s^2 ≤ B*(X/(X+Y)) := by
    calc
      _ ≤ (B*s^a/(X+Y))*s^2 := mul_le_mul_of_nonneg_right hΓ (sq_nonneg _)
      _ = _ := by
        have hpow : s^a*s^2 = X := by rw [← Real.rpow_two,← Real.rpow_add hs]
        rw [← hpow]
        ring
  rw [abs_of_nonneg hγ]
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (le_min ((div_le_one hXY).2 (le_add_of_nonneg_right hY.le))
      (div_le_div_of_nonneg_left hX.le hY (le_add_of_nonneg_left hX.le))) hB)

theorem d2sharp_radius_ratio {x s B r₀ r₁ : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hs : 0 ≤ s)
    (h₀ : x/B ≤ r₀) (h₁ : r₁ ≤ B*s) :
    r₁/r₀ ≤ B^2*(s/x) := by
  have hh := div_le_div₀ (mul_nonneg hB.le hs) h₁ (div_pos hx hB) h₀
  refine hh.trans_eq ?_
  field_simp

/-- Both physical coefficient differences fit the sharp lapse moment. -/
theorem d2sharp_coefficient_weight {n x s W Cw B loss e L K r re du due γ γe : ℝ}
    (hn : 4 ≤ n) (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1) (hW : 0 < W)
    (hCw : 0 < Cw) (hB : 1 ≤ B) (he : e ∈ Icc (0 : ℝ) 1) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    let Y := W^(2*n-1)
    let X := fun s : ℝ => s^h
    W ≤ Cw*s^β →
    0 ≤ K → K ≤ B*Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2 →
    s/B ≤ r → s/B ≤ re → |re| ≤ B*s →
    |re-r| ≤ B*e*s^(a+2-loss) →
    |du| ≤ B → |due-du| ≤ B*e*s^(2-loss) →
    0 ≤ γ → γ ≤ B*s^a/(X s+Y) →
    |γe-γ| ≤ B*e*s^(-loss)*|γ| →
    K*|(1-e)*((due/(2*re)+L*γe*re)-(du/(2*r)+L*γ*r))| ≤
      (B^5*(1+Cw^(2*n-1))+|L| *(2*B^4))*e*
        (x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2) := by
  intro a h β Y X hw hK0 hK hr hre hreMax hRad hdu hduDiff hg hgCap hgDiff
  have ha : a ≤ 1 := sub_le_self _ (by positivity : 0 ≤ 1/(2*n))
  have ha' : -1 ≤ a := by
    dsimp [a]
    have h' : 1/(2*n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hY : 0 ≤ Y := Real.rpow_nonneg hW.le _
  let damp := x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2
  have hi := retained_incoming_radius_coefficient hB hs hs1 ha he.1 hr hre hdu hRad hduDiff
  have hd := d2sharp_ingoing_damping (loss := loss) hn hx hs hs1 hW hCw hw
  have hd' : K*|due/(2*re)-du/(2*r)| ≤ B^5*(1+Cw^(2*n-1))*e*damp := by
    calc
      _ ≤ (B*Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2)*(B^4*e*s^(a-loss)) :=
        mul_le_mul hK hi (abs_nonneg _) (hK0.trans hK)
      _ = (B^5*e)*(Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2*s^(a-loss)) := by ring
      _ ≤ (B^5*e)*((1+Cw^(2*n-1))*damp) := mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) he.1)
      _ = _ := by ring
  have hg' : K*|γe*re-γ*r| ≤ (2*B^4)*e*damp := by
    have HH := retained_lapse_damped_kernel hx hs hs1 hY ha' he.1 hB
      (zero_le_one.trans hB) hreMax hRad hg hgCap hgDiff
      (hK.trans_eq (by ring))
    exact HH.trans_eq (by dsimp [damp,X,h]; ring)
  have he' : |1-e| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
    linarith only [he.1]
  calc
    _ ≤ K*(|due/(2*re)-du/(2*r)|+|L| *|γe*re-γ*r|) := by
      apply mul_le_mul_of_nonneg_left _ hK0
      rw [show due/(2*re)+L*γe*re-(du/(2*r)+L*γ*r) =
        (due/(2*re)-du/(2*r))+L*(γe*re-γ*r) by ring,abs_mul]
      refine ((mul_le_mul_of_nonneg_right he' (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ = K*|due/(2*re)-du/(2*r)|+|L| *(K*|γe*re-γ*r|) := by ring
    _ ≤ B^5*(1+Cw^(2*n-1))*e*damp+|L| *((2*B^4)*e*damp) :=
      add_le_add hd' (mul_le_mul_of_nonneg_left hg' (abs_nonneg _))
    _ = _ := by dsimp only [damp]; ring

end CriticalCollapse.Cond
