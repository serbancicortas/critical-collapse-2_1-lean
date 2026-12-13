module

public import CriticalCollapse.Proofs.RiiEps.RetainedIIFRows
public import CriticalCollapse.Proofs.RiiEps.RetainedWeights
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficientLogs

@[expose] public section

namespace CriticalCollapse.Cond

open Set RiiEps MiscBGB

/-- Convert a logarithmic defect using the strip's epsilon-weighted log bound. -/
theorem d2sharp_log_rows {s loss B e L d de : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hloss : 0 < loss) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hd : 0 < d) (hde : 0 < de) :
    let ell := 1+Real.log (1/s)
    e*ell ≤ L → |Real.log de - Real.log d| ≤ B*e*ell →
    d/de ≤ Real.exp (B*L) ∧ de/d ≤ Real.exp (B*L) ∧
    |d/de-1| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss) ∧
    |de-d| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss)*|d| := by
  intro ell hScale hLog
  have hRev : |Real.log d-Real.log de| ≤ B*e*ell := (abs_sub_comm _ _).trans_le hLog
  have h₁ := firstStrip_log_ratio_bounds hd hde hB hScale hRev
  have h₂ := firstStrip_log_ratio_bounds hde hd hB hScale hLog
  have hel : ell ≤ (1+1/loss)*s^(-loss) := by
    simpa only [ell,one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hs.le hs1),
      pow_one,Nat.cast_one,one_mul,mul_one] using logarithmic_power_loss 1 hs hs1 hloss
  have hh := mul_le_mul_of_nonneg_left hel (by positivity : 0 ≤ Real.exp (B*L)*B*e)
  refine ⟨h₁.1,h₂.1,(h₁.2.trans hh).trans_eq (by ring),?_⟩
  have hh' : |de/d-1| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss) :=
    (h₂.2.trans hh).trans_eq (by ring)
  rw [show de-d = (de/d-1)*d by field_simp,abs_mul]
  exact mul_le_mul_of_nonneg_right hh' (abs_nonneg _)

/-- The outgoing quotient size follows from the lower radius weight, with separate
radial and angular pieces. -/
theorem d2sharp_scalar_quotient {n s W a B f d : ℝ}
    (hs : 0 < s) (hW : 0 < W) (hB : 0 < B) :
    let X := s^(a+2)
    let Y := W^(2*n-1)
    let A := s^(-(1 : ℝ))
    let Z := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/X)
    (X+Y)/B ≤ d →
    |f| ≤ B*(s^(a+1)+W^(n-1)*s^(-(1/2 : ℝ))) →
    |f/d| ≤ B^2*(A+Z) := by
  intro X Y A Z hd hf
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hD := add_pos hX hY
  have hd0 : 0 < d := (div_pos hD hB).trans_le hd
  have hi : X*A = s^(a+1) := by
    dsimp [X,A]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  let c := W^(-n)*s^(-(1/2 : ℝ))
  have hj : Y*c = W^(n-1)*s^(-(1/2 : ℝ)) := by
    dsimp [Y,c]
    rw [← mul_assoc, ← Real.rpow_add hW]
    congr 2
    ring
  have hX' : X/(X+Y) ≤ 1 := (div_le_one hD).2 (le_add_of_nonneg_right hY.le)
  have hY' : Y/(X+Y) ≤ min 1 (Y/X) :=
    le_min ((div_le_one hD).2 (le_add_of_nonneg_left hX.le))
      (div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le))
  rw [abs_div,abs_of_pos hd0]
  calc
    _ ≤ (B*(X*A+Y*c))/((X+Y)/B) :=
      div_le_div₀ (by dsimp [A,c]; positivity) (by simpa only [hi,hj] using hf) (div_pos hD hB) hd
    _ = B^2*((X/(X+Y))*A+(Y/(X+Y))*c) := by
      field_simp [hB.ne',hD.ne']
    _ ≤ B^2*(A+Z) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      refine add_le_add ?_ ?_
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hX' (by positivity : 0 ≤ A)
      · change _ ≤ c*min 1 (Y/X)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_right hY' (by dsimp [c]; positivity)

/-- Size and difference rows for the scaled Bondi quotients. The scaling absorbs the
incoming factor from the first-order scalar error. -/
theorem d2sharp_scalar_rows {n a θ loss B E : ℝ}
    (ha : -1 ≤ a) (hθ : 0 < θ) (hloss : 2*θ ≤ loss)
    (hB : 1 ≤ B) (hE : 0 ≤ E) :
    ∃ C ≥ (1 : ℝ), ∀ {s W e f fe d de N Ne : ℝ},
      0 < s → s ≤ 1 → 0 < W → W ≤ 1 → e ∈ Icc 0 1 →
      let ell := 1+Real.log (1/W)
      let X := s^(a+2)
      let Y := W^(2*n-1)
      let A := s^(-(1 : ℝ))
      let Z := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/X)
      let l := s^(-loss)
      let m := l*W^(-loss)
      let ρ := s^(2*θ)
      e*ell ≤ E →
      (X+Y)/B ≤ d → (X+Y)/B ≤ de →
      |d/de| ≤ B → |d/de-1| ≤ B*e*l →
      |f| ≤ B*(s^(a+1)+W^(n-1)*s^(-(1/2 : ℝ))) →
      |fe-(1-e)*f| ≤ B*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*W^(n-1)*s^(-(1/2 : ℝ))) →
      |N| ≤ B*A → |Ne-(1-e)*N| ≤ B*θ⁻¹^2*e*s^((a-1)/2-2*θ) →
      |ρ*(f/d)| ≤ C*(A+Z) ∧ |ρ*(fe/de)| ≤ C*(A+Z) ∧ |ρ*N| ≤ C*A ∧
      |ρ*(fe/de)-(1-e)*(ρ*(f/d))| ≤ C*e*(l*A+(l+m)*Z) ∧
      |ρ*Ne-(1-e)*(ρ*N)| ≤ C*e*l*A := by
  have hB0 := zero_lt_one.trans_le hB
  have hl : 0 < loss := (by positivity : 0 < 2*θ).trans_le hloss
  let H := B+B*θ⁻¹^2*(1+E)+loss+1
  have hBH : B ≤ H := by
    dsimp only [H]
    linarith only [hl,show 0 ≤ B*θ⁻¹^2*(1+E) by positivity]
  have hH : 1 ≤ H := hB.trans hBH
  let Cf := (2*(H^2*(1+θ⁻¹^2*(1+loss⁻¹))))^3
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  let C := H^2+Cf+1
  have hH2C : H^2 ≤ C :=
    (le_add_of_nonneg_right hCf).trans (le_add_of_nonneg_right zero_le_one)
  have hCfC : Cf ≤ C :=
    (le_add_of_nonneg_left (sq_nonneg H)).trans (le_add_of_nonneg_right zero_le_one)
  have hC : 1 ≤ C := (one_le_pow₀ hH).trans hH2C
  refine ⟨C,hC,?_⟩
  intro s W e f fe d de N Ne hs hs1 hW hW1 he ell X Y A Z l m ρ hEps hd hde hRatio hRel hf hP hN hQ
  have he0 : 0 ≤ e := he.1
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hs.le _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hs.le hs1 (by positivity)
  let T := W^(n-1)*s^(-(1/2 : ℝ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hWidth : 0 ≤ ell := by
    dsimp only [ell]
    rw [one_div,Real.log_inv]
    linarith only [Real.log_nonpos hW.le hW1]
  have hPow : ρ*s^(a+1-2*θ) = s^(a+1) := by
    dsimp [ρ]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hP' : |ρ*fe-(1-e)*(ρ*f)| ≤ H*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*T) := by
    rw [show ρ*fe-(1-e)*(ρ*f) = ρ*(fe-(1-e)*f) by ring,
      abs_mul,abs_of_nonneg hρ]
    apply ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
    exact hP.trans (by dsimp [T]; rw [mul_assoc ell]; gcongr)
  have hf' : |ρ*f| ≤ H*(s^(a+1)+T) := by
    rw [abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hf.trans (by dsimp [T]; gcongr))
  have hfe' : |ρ*fe| ≤ H*(s^(a+1)+T) := by
    have he' : |1-e| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he.2)]; linarith only [he.1]
    have hp : |ρ*(fe-(1-e)*f)| ≤ B*θ⁻¹^2*(s^(a+1)+E*T) := by
      rw [abs_mul,abs_of_nonneg hρ]
      calc
        _ ≤ ρ*(B*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*T)) :=
          mul_le_mul_of_nonneg_left (by simpa only [T,mul_assoc] using hP) hρ
        _ = B*θ⁻¹^2*(e*(ρ*s^(a+1-2*θ))+(e*ell)*(ρ*T)) := by ring
        _ ≤ _ := by
          rw [hPow]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            ((mul_le_mul_of_nonneg_right he.2 (Real.rpow_nonneg hs.le _)).trans_eq (one_mul _))
            (mul_le_mul hEps ((mul_le_mul_of_nonneg_right hρ1 hT).trans_eq (one_mul _))
              (mul_nonneg hρ hT) hE)
    calc
      _ = |ρ*(fe-(1-e)*f)+(1-e)*(ρ*f)| := by congr 1; ring
      _ ≤ |ρ*(fe-(1-e)*f)|+|1-e| *|ρ*f| := by
        simpa only [abs_mul] using abs_add_le (ρ*(fe-(1-e)*f)) ((1-e)*(ρ*f))
      _ ≤ B*θ⁻¹^2*(s^(a+1)+E*T)+B*(s^(a+1)+T) := by
        refine add_le_add hp ?_
        rw [abs_mul, abs_of_nonneg hρ]
        exact ((mul_le_mul he' (mul_le_mul_of_nonneg_right hρ1 (abs_nonneg f))
          (mul_nonneg hρ (abs_nonneg _)) zero_le_one).trans_eq (by simp)).trans hf
      _ ≤ H*(s^(a+1)+T) := by
        dsimp only [H]
        have hs0 := Real.rpow_nonneg hs.le (a+1)
        nlinarith only [show 0 ≤ B*θ⁻¹^2*E*s^(a+1) by positivity,
          show 0 ≤ B*θ⁻¹^2*T by positivity,show 0 ≤ (loss+1)*(s^(a+1)+T) by positivity]
  have hEll : ell ≤ H*loss⁻¹*W^(-loss) := by
    have h := logarithmic_power_loss 1 hW hW1 hl
    have heq : ell = 1+|Real.log W| := by
      simp [ell,one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hW.le hW1)]
    rw [heq]
    have hh : 1+1/loss ≤ H*loss⁻¹ := by
      rw [← div_eq_mul_inv,one_add_div (ne_of_gt hl)]
      exact div_le_div_of_nonneg_right (by
        dsimp only [H]
        linarith only [hB, show 0 ≤ B*θ⁻¹^2*(1+E) by positivity]) hl.le
    exact (by simpa only [pow_one,Nat.cast_one,one_mul,mul_one] using h :
        1+|Real.log W| ≤ (1+1/loss)*W^(-loss)).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  have hR : (X+Y)/H ≤ d := (div_le_div_of_nonneg_left (by dsimp [X,Y]; positivity) hB0 hBH).trans hd
  have hRe : (X+Y)/H ≤ de := (div_le_div_of_nonneg_left (by dsimp [X,Y]; positivity) hB0 hBH).trans hde
  have hQ' : |ρ*Ne-(1-e)*(ρ*N)| ≤ H*θ⁻¹^2*e*s^((a-1)/2-2*θ) := by
    rw [show ρ*Ne-(1-e)*(ρ*N) = ρ*(Ne-(1-e)*N) by ring,abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hQ.trans (by gcongr))
  obtain ⟨hOut,hIn⟩ := retained_iif_scalar_rows (B := H) (eta := loss)
    hs hs1 hW hθ hl hloss ha hH he.1 he.2 ell hEll hR (hRatio.trans hBH)
    (hRel.trans (by dsimp [l]; gcongr)) hf' (by simpa only [T,mul_assoc] using hP') hQ'
  rw [← mul_div_assoc ρ f d, ← mul_div_assoc ρ fe de]
  refine ⟨(d2sharp_scalar_quotient hs hW (zero_lt_one.trans_le hH) hR hf').trans (by
      dsimp [A,Z]; gcongr),
    (d2sharp_scalar_quotient hs hW (zero_lt_one.trans_le hH) hRe hfe').trans (by
      dsimp [A,Z]; gcongr),?_,hOut.trans ?_,hIn.trans ?_⟩
  · rw [abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hN.trans (mul_le_mul_of_nonneg_right
        (hBH.trans ((le_self_pow₀ hH (by norm_num : 2 ≠ 0)).trans hH2C)) (by dsimp [A]; positivity)))
  · change Cf*e*(l*A+(l+m)*Z) ≤ _
    gcongr
  · change Cf*e*l*A ≤ _
    gcongr

end CriticalCollapse.Cond
