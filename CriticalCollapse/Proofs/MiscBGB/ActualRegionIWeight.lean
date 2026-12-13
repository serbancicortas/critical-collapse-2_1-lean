module

public import CriticalCollapse.Proofs.MiscBGB.ActualRegionI
public import CriticalCollapse.Proofs.MiscBGB.FirstStripWeights

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem Ri211

/-- IIF-GAM Region I denominator comparison (II-F-CLOSE sections 2.1,5):
the actual lower matching-curve inequality gives X <= K^(-q)Y in raw v.
The matching coefficient is retained. -/
theorem caseI_raw_X_le_Y {q U T K : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hU : 0 < U) (hU1 : U ≤ 1)
    (hK : 0 < K) (hR : K * U ^ (q+2) ≤ T) :
    U ^ (q+2) ≤ K ^ (-q) * T ^ q := by
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ K * U ^ (q+2)) hR hq
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hU.le] at hh
  have he : (q+2)*q ≤ q+2 := by nlinarith only [hq,hq1]
  have hp := Real.rpow_le_rpow_of_exponent_ge hU hU1 he
  have hm := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K ^ q)).trans hh
  have hc : K ^ (-q) * K ^ q = 1 := by rw [← Real.rpow_add hK]; simp
  have ht := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K ^ (-q))
  simpa only [← mul_assoc,hc,one_mul] using ht

/-- IIF-GAM lower-Jacobian algebra (II-F-CLOSE section 5): a genuine
radial-Jacobian lower bound supplies the squared denominator of W. -/
theorem background_W_denominator {X Y B Z N rv : ℝ}
    (hX : 0 ≤ X) (hY : 0 < Y) (hZ : 0 ≤ Z)
    (hXY : X ≤ B*Y) (hN : N ≤ Z/Y) (hRV : Y ≤ rv) :
    N / rv ≤ (1+B)^2 * Z / (X+Y)^2 := by
  have hv : 0 < rv := hY.trans_le hRV
  have hS : 0 < X+Y := add_pos_of_nonneg_of_pos hX hY
  have hSY : X+Y ≤ (1+B)*Y := by nlinarith only [hXY]
  have hbase : N / rv ≤ Z / Y^2 := by
    apply (div_le_iff₀ hv).2
    calc
      N ≤ Z/Y := hN
      _ = (Z/Y^2)*Y := by field_simp
      _ ≤ (Z/Y^2)*rv := mul_le_mul_of_nonneg_left hRV (by positivity)
  apply hbase.trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hY) (sq_pos_of_pos hS)).2
  have hsquare : (X+Y)^2 ≤ ((1+B)*Y)^2 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hsquare hZ
  nlinarith only [hm]

/-- IIF-GAM actual Region I source support (II-F-CLOSE section 5):
the selected background's true radial-Jacobian lower bound yields W
with the same squared X+Y denominator as Region II. Derivatives here
are raw within-domain derivatives and their exact outgoing Jacobian
factors. Transfer to the common first-strip solution remains separate. -/
theorem bgSource_regionI_W_bound {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let D := regionK (b0c n ^ 2)
        ((4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
      let O := bgSourceLapse hn hΛ uIn
      let r := bgSourceRadius hn hΛ uIn
      ∀ p ∈ D,
        let q := b0c n ^ 2
        let J := 2 * (n : ℝ) * |p.2| ^ q
        (O p / partialV D r p) * r p / (J * partialV D r p) ≤
          C * |p.1| ^ (q+1) / (|p.1| ^ (q+2) + |p.2| ^ q)^2 := by
  obtain ⟨C0,hC0,U,hU,hU1,hUS,H⟩ := bgSource_regionI_bounds hn hΛ
  let q := b0c n ^ 2
  let K := (4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  let B := K ^ (-q)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(1+B)^2*C0,by positivity,U,hU,hU1,hUS,?_⟩
  intro uIn huIn hcut D O r p hp q0 J
  have hb := H uIn huIn hcut p hp
  have hq := (b0Par_c_sq_mem n hn).1
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 7/8).trans hq.1
  have hv0 : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hUp : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hTp : 0 < |p.2| := abs_pos.mpr hv0.ne
  have hUle1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    have hh : |uIn| = -uIn := abs_of_neg huIn
    linarith only [hp.1,hcut,hU1,hh]
  have hregion : K * |p.1| ^ (q+2) ≤ |p.2| := by
    rw [abs_of_neg hv0]
    have hh := hp.2.2.2
    change p.2 ≤ -(K * |p.1| ^ (q+2)) at hh
    linarith only [hh]
  have hXY := caseI_raw_X_le_Y hq0 hq.2.le hUp hUle1 hK hregion
  have hrad : 0 ≤ r p ∧ r p ≤ |p.1| := by
    constructor
    · exact (div_nonneg (sub_nonneg.mpr hp.2.2.1) (by norm_num)).trans hb.2.2.2.2.1
    · have hr := hb.2.2.2.2.2.1
      rw [abs_of_neg hp.2.1]
      linarith only [hr,hv0,hp.2.2.1]
  have hgamma := hb.2.2.2.2.2.2.2.1
  have hgamma' : O p / partialV D r p ≤ C0 * |p.1| ^ q / |p.2| ^ q := by
    simpa only [Real.div_rpow (abs_nonneg _) (abs_nonneg _),mul_div_assoc] using hgamma
  have hN : (O p / partialV D r p) * r p ≤ C0 * |p.1| ^ (q+1) / |p.2| ^ q := by
    calc
      _ ≤ (C0 * |p.1| ^ q / |p.2| ^ q) * r p :=
        mul_le_mul_of_nonneg_right hgamma' hrad.1
      _ ≤ (C0 * |p.1| ^ q / |p.2| ^ q) * |p.1| := by gcongr; exact hrad.2
      _ = _ := by rw [Real.rpow_add hUp,Real.rpow_one]; ring
  have hRV : |p.2| ^ q ≤ J * partialV D r p := by
    have hh := mul_le_mul_of_nonneg_left hb.1 (by positivity : 0 ≤ J)
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hY : 0 < |p.2| ^ q := Real.rpow_pos_of_pos hTp _
    dsimp only [J,q0] at hh ⊢
    nlinarith only [hh,mul_pos hY (by linarith only [hnR] : 0 < (n : ℝ)-2)]
  have hw := background_W_denominator (by positivity : 0 ≤ |p.1| ^ (q+2))
    (Real.rpow_pos_of_pos hTp q) (by positivity : 0 ≤ C0 * |p.1| ^ (q+1)) hXY hN hRV
  simpa only [mul_assoc] using hw

end CriticalCollapse.MiscBGB
