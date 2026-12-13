module

public import CriticalCollapse.Proofs.BdFam.Calculus
public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.BdFam.Weighted

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph node BD-NPHI, Step 1 (P65-BONDI-DIFFS L.178–182): the wave
equation retains both outgoing-coordinate powers in its slope majorant.
This is an algebraic estimate, used below with the landed Bondi identity. -/
theorem nphi_wave_bound {n : ℕ} {U s a A Cr r ru rw phiu phiw X : ℝ}
    (hU : 0 < U) (hs : 0 ≤ s) (hA : 0 ≤ A) (hCr : 0 < Cr)
    (hr : U / Cr ≤ r)
    (hru : |ru| ≤ A) (hrw : |rw| ≤ A * (U ^ (a + 2) + s ^ (2 * n - 1)))
    (hphiu : |phiu| ≤ A * U ^ (-1 : ℝ))
    (hphiw : |phiw| ≤ A * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ)))
    (hwave : X = -(ru * phiw + rw * phiu) / (2 * r)) :
    |X| ≤ (A ^ 2 * Cr) *
      (U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by
  have hr0 : 0 < r := (div_pos hU hCr).trans_le hr
  have hUr : U ≤ Cr * r := by nlinarith [(div_le_iff₀ hCr).mp hr]
  let S := U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h1 : U ^ (a + 1) = U * U ^ a := by rw [Real.rpow_add hU, Real.rpow_one]; ring
  have h2 : U ^ (-1 / 2 : ℝ) = U * U ^ (-3 / 2 : ℝ) := by
    calc
      _ = U ^ ((1 : ℝ) + (-3 / 2)) := by norm_num
      _ = U ^ (1 : ℝ) * U ^ (-3 / 2 : ℝ) := Real.rpow_add hU _ _
      _ = _ := by rw [Real.rpow_one]
  have h3 : U ^ (a + 2) * U ^ (-1 : ℝ) = U * U ^ a := by
    rw [← Real.rpow_add hU]
    rw [← h1]
    congr 1
    ring
  have h4 : U ^ (-1 : ℝ) = U * U ^ (-2 : ℝ) := by
    calc
      _ = U ^ ((1 : ℝ) + (-2)) := by norm_num
      _ = U ^ (1 : ℝ) * U ^ (-2 : ℝ) := Real.rpow_add hU _ _
      _ = _ := by rw [Real.rpow_one]
  have hnum : |ru * phiw + rw * phiu| ≤ 2 * A ^ 2 * U * S := by
    calc
      _ ≤ |ru| * |phiw| + |rw| * |phiu| := by simpa only [abs_mul] using abs_add_le (ru * phiw) (rw * phiu)
      _ ≤ A * (A * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ))) +
          (A * (U ^ (a + 2) + s ^ (2 * n - 1))) * (A * U ^ (-1 : ℝ)) := by gcongr
      _ = A ^ 2 * (U ^ (a + 1) + s ^ (n - 1) * U ^ (-1 / 2 : ℝ) +
          U ^ (a + 2) * U ^ (-1 : ℝ) + s ^ (2 * n - 1) * U ^ (-1 : ℝ)) := by ring
      _ = A ^ 2 * U * (2 * U ^ a + s ^ (n - 1) * U ^ (-3 / 2 : ℝ) +
          s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by
        rw [h3, h1, h2, h4]
        ring
      _ ≤ _ := by
        have hrem : 0 ≤ A ^ 2 * U *
            (s ^ (n - 1) * U ^ (-3 / 2 : ℝ) + s ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by positivity
        dsimp [S]
        nlinarith [hrem]
  rw [hwave, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * r)]
  apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
  change |ru * phiw + rw * phiu| ≤ (A ^ 2 * Cr) * S * (2 * r)
  have h := mul_le_mul_of_nonneg_left hUr (by positivity : 0 ≤ 2 * A ^ 2 * S)
  nlinarith

/-- Graph node BD-NPHI, integrated weighted slope (P65-BONDI-DIFFS
L.181–184): bounding each coordinate power by the initial strip width
retains its n-th or 2n-th power after integration. -/
theorem weighted_slope_integral {n : ℕ} (hn : 1 ≤ n)
    {d : ℝ → ℝ} {a b U c C : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hU : 0 < U) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Icc a b, |d x| ≤ C *
      (U ^ c + |x| ^ (n - 1) * U ^ (-3 / 2 : ℝ) + |x| ^ (2 * n - 1) * U ^ (-2 : ℝ))) :
    (∫ x in a..b, |d x|) ≤ C *
      (|a| * U ^ c + |a| ^ n * U ^ (-3 / 2 : ℝ) + |a| ^ (2 * n) * U ^ (-2 : ℝ)) := by
  have ha : a ≤ 0 := hab.trans hb
  have hsup : ∀ x ∈ Icc a b, |d x| ≤ C *
      (U ^ c + |a| ^ (n - 1) * U ^ (-3 / 2 : ℝ) + |a| ^ (2 * n - 1) * U ^ (-2 : ℝ)) := by
    intro x hx
    have hxa : |x| ≤ |a| := by rw [abs_of_nonpos (hx.2.trans hb), abs_of_nonpos ha]; linarith [hx.1]
    apply (hbound x hx).trans
    gcongr
  have hi := integral_abs_le_length_of_bound hab hsup
  have hlen : b - a ≤ |a| := by rw [abs_of_nonpos ha]; linarith
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have he1 : |a| * |a| ^ (n - 1) = |a| ^ n := by
    rw [← pow_succ']; congr 1; omega
  have he2 : |a| * |a| ^ (2 * n - 1) = |a| ^ (2 * n) := by
    rw [← pow_succ']; congr 1; omega
  calc
    _ ≤ |a| * (C * (U ^ c + |a| ^ (n - 1) * U ^ (-3 / 2 : ℝ) +
      |a| ^ (2 * n - 1) * U ^ (-2 : ℝ))) := hi'
    _ = C * (|a| * U ^ c + (|a| * |a| ^ (n - 1)) * U ^ (-3 / 2 : ℝ) +
      (|a| * |a| ^ (2 * n - 1)) * U ^ (-2 : ℝ)) := by ring
    _ = _ := by rw [he1, he2]

/-- Graph node BD-NPHI, chart comparison (P65-BONDI-DIFFS L.184–185):
the two weighted variations share the source constant
C11=2 C10 (1+kappa)^(2n). -/
theorem weighted_variations_combine {n : ℕ} (hn : 1 ≤ n)
    {W We kappa U a C Ie Ib : ℝ} (hW : 0 ≤ W) (hWe : 0 ≤ We)
    (hkappa : 0 ≤ kappa) (hU : 0 < U) (hC : 0 ≤ C)
    (hwidth : We ≤ kappa * W)
    (he : Ie ≤ C * (We * U ^ a + We ^ n * U ^ (-3 / 2 : ℝ) + We ^ (2 * n) * U ^ (-2 : ℝ)))
    (hb : Ib ≤ C * (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ))) :
    Ie + Ib ≤ (2 * C * (1 + kappa) ^ (2 * n)) *
      (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ)) := by
  let H := (1 + kappa) ^ (2 * n)
  have hbase : 1 ≤ 1 + kappa := by linarith
  have hH : 1 ≤ H := one_le_pow₀ hbase
  have hkH : kappa ≤ H := by
    calc
      _ ≤ 1 + kappa := by linarith
      _ = (1 + kappa) ^ 1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  have hkn : kappa ^ n ≤ H := by
    calc
      _ ≤ (1 + kappa) ^ n := pow_le_pow_left₀ hkappa (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  have hk2n : kappa ^ (2 * n) ≤ H := pow_le_pow_left₀ hkappa (by linarith) _
  have hen : We ^ n ≤ H * W ^ n := by
    calc
      _ ≤ (kappa * W) ^ n := pow_le_pow_left₀ hWe hwidth _
      _ = kappa ^ n * W ^ n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hkn (by positivity)
  have he2n : We ^ (2 * n) ≤ H * W ^ (2 * n) := by
    calc
      _ ≤ (kappa * W) ^ (2 * n) := pow_le_pow_left₀ hWe hwidth _
      _ = kappa ^ (2 * n) * W ^ (2 * n) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hk2n (by positivity)
  have he1 : We ≤ H * W := hwidth.trans (mul_le_mul_of_nonneg_right hkH hW)
  have he' : Ie ≤ (C * H) * (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ)) := by
    calc
      _ ≤ C * ((H * W) * U ^ a + (H * W ^ n) * U ^ (-3 / 2 : ℝ) +
        (H * W ^ (2 * n)) * U ^ (-2 : ℝ)) := by apply he.trans; gcongr
      _ = _ := by ring
  have hb' : Ib ≤ (C * H) * (W * U ^ a + W ^ n * U ^ (-3 / 2 : ℝ) + W ^ (2 * n) * U ^ (-2 : ℝ)) := by
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  change Ie + Ib ≤ (2 * C * H) * _
  nlinarith

end CriticalCollapse.BdFam
