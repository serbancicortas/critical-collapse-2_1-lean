module

public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set GarfExact EpsChainB

/-- RR64B-CLOSE §4.4. The explicit Garfinkle logarithmic lapse has
leading term `-c²/v`. The remainder has the product of the two
inverse-square-root weights. -/
theorem rr64b1_garfLapseLeading {c : ℝ} {p : ℝ × ℝ} (hp : p ∈ D0) (hc : c^2 ≤ 1) :
    |logV c p + c^2/p.2| ≤ 2*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) := by
  obtain ⟨ha,hb,_,hbb⟩ := garfExact_roots hp
  have hSum := add_pos ha hb
  have hg : logV c p + c^2/p.2 = -(2*c^2)/(b p*(a p+b p)) := by
    rw [show p.2 = -(b p)^2 by linarith only [hbb]]
    simp only [logV]
    field_simp [hb.ne',hSum.ne']
    ring
  rw [hg,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*c^2),
    abs_of_pos (mul_pos hb hSum)]
  have haW : |p.1|^(-(1/2):ℝ) = (a p)⁻¹ := by
    rw [abs_of_neg (hp.1.trans_lt hp.2),Real.rpow_neg (neg_nonneg.mpr (hp.1.trans_lt hp.2).le)]
    simp only [a,Real.sqrt_eq_rpow]
  have hbW : |p.2|^(-(1/2):ℝ) = (b p)⁻¹ := by
    rw [abs_of_neg hp.2,Real.rpow_neg (neg_nonneg.mpr hp.2.le)]
    simp only [b,Real.sqrt_eq_rpow]
  rw [haW,hbW]
  calc
    _ ≤ 2/(b p*(a p+b p)) :=
      div_le_div_of_nonneg_right (by linarith only [hc])
        (mul_pos hb hSum).le
    _ ≤ 2/(b p*a p) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hb ha)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.le) hb.le)
    _ = _ := by rw [div_eq_mul_inv,mul_inv,mul_comm ((b p)⁻¹)]

/-- RR64B-CLOSE §4.4 and RR-F1-L1 (R-I) at order one. The raw power
Jacobian cancels the leading Garfinkle term exactly. The signed
physical anomaly transforms with the outgoing power Jacobian. -/
theorem rr64b1_rawLapseWeight {n c δ C physical anomaly : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ D0) (hU : |p.1| ≤ 1) (hc : c^2 < 1)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) :
    let a := c^2
    let b := 1-a
    let m := 1/(2*b)
    let V := negativePowerChart b p.2
    let J := 2*m*|p.2|^a
    m ≤ n →
    |physical-logV c p-anomaly| ≤ C*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) →
    |J*physical-((b-1)/b)/V-J*anomaly| ≤
      (2*n*(C+2))*(|V|^(m-1)*|p.1|^(-(1/2):ℝ)) := by
  intro a b m V J hm hErr
  have hb : 0 < b := sub_pos.mpr hc
  have hX := abs_pos.mpr (hp.1.trans_lt hp.2).ne
  have hY := abs_pos.mpr hp.2.ne
  have hV : V = -|p.2|^b := by dsimp only [V,negativePowerChart]; rw [abs_of_neg hp.2]
  have hmEq : 2*m = b⁻¹ := by
    change 2*(1/(2*b)) = b⁻¹
    field_simp [show b ≠ 0 from hb.ne']
  have hExp : a + (-1:ℝ) = -b := by dsimp only [b]; ring
  have hExponent : a+(-(1/2):ℝ) = b*(m-1) := by
    have hh : b*m = 1/2 := by
      change b*(1/(2*b)) = 1/2
      field_simp [show b ≠ 0 from hb.ne']
    rw [mul_sub,hh,mul_one]
    dsimp only [b]
    ring
  have hCancel : ((b-1)/b)/V = -J*(a/p.2) := calc
    _ = (a/b)*(|p.2|^b)⁻¹ := by
      rw [hV,div_neg,← neg_div,← neg_div,show -(b-1) = a by dsimp [b]; ring,div_eq_mul_inv (a/b)]
    _ = (2*m*a)*|p.2|^(-b) := by rw [Real.rpow_neg hY.le,hmEq]; ring
    _ = (2*m*a)*(|p.2|^a*|p.2|^(-1:ℝ)) := by rw [← Real.rpow_add hY,hExp]
    _ = -J*(a/p.2) := by
      dsimp only [J]
      rw [Real.rpow_neg_one,abs_of_neg hp.2,inv_neg]
      ring
  have hXpow : |p.1|^δ ≤ 1 := Real.rpow_le_one hX.le hU hδ
  have hSqrt : Real.sqrt |p.1| ≤ |p.1|^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hX hU (by norm_num)
  have hSqrtY : (Real.sqrt |p.2|)⁻¹ = |p.2|^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hY.le]
  have hWeight : |p.1|^δ*Real.sqrt (|p.1|/|p.2|) ≤
      |p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ) := calc
    _ ≤ Real.sqrt (|p.1|/|p.2|) := mul_le_of_le_one_left (Real.sqrt_nonneg _) hXpow
    _ = Real.sqrt |p.1| * |p.2|^(-(1/2):ℝ) := by
      rw [Real.sqrt_div hX.le,div_eq_mul_inv,hSqrtY]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSqrt (by positivity)
  have hG := rr64b1_garfLapseLeading hp hc.le
  have hSum : |physical-anomaly+a/p.2| ≤
      (C+2)*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) := calc
    _ = |(physical-logV c p-anomaly)+(logV c p+a/p.2)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans
      ((add_le_add (hErr.trans (mul_le_mul_of_nonneg_left hWeight hC)) hG).trans_eq (by ring))
  have hScaled : |p.2|^a*|p.2|^(-(1/2):ℝ) = |V|^(m-1) := by
    rw [← Real.rpow_add hY,hExponent,hV,abs_neg,abs_of_nonneg (Real.rpow_nonneg hY.le _),
      Real.rpow_mul hY.le]
  have hJ : 0 ≤ J := by dsimp [J,m]; positivity
  rw [hCancel,show J*physical- -J*(a/p.2)-J*anomaly = J*(physical-anomaly+a/p.2) by ring,
    abs_mul,abs_of_nonneg hJ]
  calc
    _ ≤ J*((C+2)*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ))) :=
      mul_le_mul_of_nonneg_left hSum hJ
    _ = (2*m*(C+2))*(|V|^(m-1)*|p.1|^(-(1/2):ℝ)) := by rw [← hScaled]; dsimp [J]; ring
    _ ≤ _ := by gcongr

end CriticalCollapse.RrChainD
