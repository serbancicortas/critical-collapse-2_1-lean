module

public import CriticalCollapse.Proofs.GtMisc.LowEstimate

@[expose] public section
namespace CriticalCollapse.GtMisc
open SmallSet2

/-- Graph node GT-CT-14L: the source lower
constant bounds the exponential Lipschitz constant by k, rather than exp(2k). -/
theorem gtCt14L_expDifference {a b k : ℝ}
    (ha : Real.exp |a| ≤ k) (hb : Real.exp |b| ≤ k) :
    |Real.exp a-Real.exp b| ≤ k * |a-b| := by
  have he := Goursat.abs_exp_sub_exp_le (le_max_left |a| |b|) (le_max_right |a| |b|)
  have hmax : Real.exp (max |a| |b|) ≤ k := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha
  exact he.trans (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))

/-- Graph node GT-CT-14L, scalar-source algebra:
QW differences have the claimed 4k^4 coefficient from the separate radius
and scalar difference seminorms. -/
theorem gtCt14L_scalarAlgebra {k δ R W P q z u v x y a b c d : ℝ}
    (hk : 1 ≤ k) (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hq : |q| ≤ k) (_hz : |z| ≤ k) (hqz : |q-z| ≤ k^2*δ*R)
    (hu : |u| ≤ k) (hv : |v| ≤ k) (hx : |x| ≤ k) (hy : |y| ≤ k)
    (hc : |c| ≤ k) (hd : |d| ≤ k)
    (huv : |u-x| ≤ R) (hvy : |v-y| ≤ R)
    (hac : |a-c| ≤ P) (hbd : |b-d| ≤ P) :
    |q*(-u*a+v*b)-z*(-x*c+y*d)| ≤ 4*k^4*(R+W+P) := by
  have hk0 : 0 ≤ k := by linarith
  have hk24 : k^2 ≤ k^4 := by
    have h1 : 1 ≤ k^2 := by nlinarith
    nlinarith [sq_nonneg (k^2-1)]
  have hprod : |(-u*a+v*b)-(-x*c+y*d)| ≤ 2*k*P+2*k*R := by
    have he : (-u*a+v*b)-(-x*c+y*d)=-(u*a-x*c)+(v*b-y*d) := by ring
    rw [he]
    calc _ ≤ |u*a-x*c| + |v*b-y*d| := by
           simpa only [abs_neg] using abs_add_le (-(u*a-x*c)) (v*b-y*d)
      _ ≤ (|u| * |a-c| + |c| * |u-x|)+(|v| * |b-d| + |d| * |v-y|) :=
        add_le_add (gtCt14Uniqueness_productDifference _ _ _ _)
          (gtCt14Uniqueness_productDifference _ _ _ _)
      _ ≤ (k*P+k*R)+(k*P+k*R) := by gcongr
      _ = _ := by ring
  have hval : |-x*c+y*d| ≤ 2*k^2 := by
    calc _ ≤ |x| * |c| + |y| * |d| := by
           simpa only [abs_mul,abs_neg] using abs_add_le (-x*c) (y*d)
      _ ≤ k*k+k*k := by gcongr
      _ = _ := by ring
  calc _ ≤ |q| * |(-u*a+v*b)-(-x*c+y*d)| + |-x*c+y*d| * |q-z| :=
        gtCt14Uniqueness_productDifference _ _ _ _
    _ ≤ k*(2*k*P+2*k*R)+(2*k^2)*(k^2*δ*R) := by gcongr
    _ ≤ k*(2*k*P+2*k*R)+(2*k^2)*(k^2*1*R) := by gcongr
    _ = 2*k^2*P+2*k^2*R+2*k^4*R := by ring
    _ ≤ 2*k^4*P+2*k^4*R+2*k^4*R := by gcongr
    _ ≤ 4*k^4*(R+W+P) := by
      nlinarith [mul_nonneg (pow_nonneg hk0 4) hW,
        mul_nonneg (pow_nonneg hk0 4) hP]

/-- Graph node GT-CT-14L, lapse-source algebra. -/
theorem gtCt14L_lapseAlgebra {k δ R W P Λ A B a b c d : ℝ}
    (hk : 1 ≤ k) (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hΛ : |Λ| ≤ k) (hA : Real.exp |A| ≤ k) (hB : Real.exp |B| ≤ k)
    (hAB : |A-B| ≤ δ*W)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hc : |c| ≤ k) (hd : |d| ≤ k)
    (hac : |a-c| ≤ P) (hbd : |b-d| ≤ P) :
    |(a^2-b^2+2 * |Λ| * Real.exp A)-(c^2-d^2+2 * |Λ| * Real.exp B)| ≤
      6*k^2*(R+W+P) := by
  have hk0 : 0 ≤ k := by linarith
  have hk12 : k ≤ k^2 := by nlinarith
  have he : (a^2-b^2+2 * |Λ| * Real.exp A)-(c^2-d^2+2 * |Λ| * Real.exp B)=
      (a^2-c^2)-(b^2-d^2)+2 * |Λ| * (Real.exp A-Real.exp B) := by ring
  rw [he]
  have hexp : |Real.exp A-Real.exp B| ≤ k*(δ*W) :=
    (gtCt14L_expDifference hA hB).trans (mul_le_mul_of_nonneg_left hAB hk0)
  calc _ ≤ |a^2-c^2| + |b^2-d^2| + 2 * |Λ| * |Real.exp A-Real.exp B| := by
         refine (abs_add_le _ _).trans ?_
         rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_abs]
         exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|a| + |c|) * |a-c| + (|b| + |d|) * |b-d| + 2 * |Λ| * |Real.exp A-Real.exp B| :=
      add_le_add (add_le_add (gtCt14Uniqueness_squareDifference _ _)
        (gtCt14Uniqueness_squareDifference _ _)) le_rfl
    _ ≤ (k+k)*P+(k+k)*P+2*k*(k*(δ*W)) := by gcongr
    _ ≤ (k+k)*P+(k+k)*P+2*k*(k*(1*W)) := by gcongr
    _ = 4*k*P+2*k^2*W := by ring
    _ ≤ 4*k^2*P+2*k^2*W := by gcongr
    _ ≤ 6*k^2*(R+W+P) := by
      nlinarith [mul_nonneg (sq_nonneg k) hR,mul_nonneg (sq_nonneg k) hW,
        mul_nonneg (sq_nonneg k) hP]

/-- Graph node GT-CT-14L: radius-source algebra
for the source value, retaining the required factor delta. -/
theorem gtCt14L_radiusValueAlgebra {k δ R W P Λ A B r s : ℝ}
    (hk : 1 ≤ k) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hΛ : |Λ| ≤ k) (hA : Real.exp |A| ≤ k) (hB : Real.exp |B| ≤ k)
    (hs : |s| ≤ k) (hrs : |r-s| ≤ δ*R) (hAB : |A-B| ≤ δ*W) :
    |2 * |Λ| * Real.exp A*r-2 * |Λ| * Real.exp B*s| ≤ 4*k^3*δ*(R+W+P) := by
  have hk0 : 0 ≤ k := by linarith
  have hk23 : k^2 ≤ k^3 := by
    calc k^2 = k^2*1 := by ring
      _ ≤ k^2*k := mul_le_mul_of_nonneg_left hk (sq_nonneg _)
      _ = k^3 := by ring
  have hA' : |Real.exp A| ≤ k := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (le_abs_self A)).trans hA
  have hexp : |Real.exp A-Real.exp B| ≤ k*(δ*W) :=
    (gtCt14L_expDifference hA hB).trans (mul_le_mul_of_nonneg_left hAB hk0)
  have he : 2 * |Λ| * Real.exp A*r-2 * |Λ| * Real.exp B*s=
    2 * |Λ| * (Real.exp A*r-Real.exp B*s) := by ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_abs]
  calc _ ≤ 2 * |Λ| * (|Real.exp A| * |r-s| + |s| * |Real.exp A-Real.exp B|) :=
        mul_le_mul_of_nonneg_left (gtCt14Uniqueness_productDifference _ _ _ _) (by positivity)
    _ ≤ 2*k*(k*(δ*R)+k*(k*(δ*W))) := by gcongr
    _ = 2*k^2*δ*R+2*k^3*δ*W := by ring
    _ ≤ 2*k^3*δ*R+2*k^3*δ*W := by gcongr
    _ ≤ 4*k^3*δ*(R+W+P) := by
      nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hk0 3) hδ) hR,
        mul_nonneg (mul_nonneg (pow_nonneg hk0 3) hδ) hW,
        mul_nonneg (mul_nonneg (pow_nonneg hk0 3) hδ) hP]

/-- Graph node GT-CT-14L: derivative radius-source
algebra, using the common centre jet to bound the radius differences. -/
theorem gtCt14L_radiusDerivativeAlgebra {k R W P Λ A B r s dr ds dw dz : ℝ}
    (hk : 1 ≤ k) (hR : 0 ≤ R) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hΛ : |Λ| ≤ k) (hA : Real.exp |A| ≤ k) (hB : Real.exp |B| ≤ k)
    (hr : |r| ≤ k) (hs : |s| ≤ k) (hds : |ds| ≤ k) (hdw : |dw| ≤ k)
    (hrs : |r-s| ≤ R) (hdr : |dr-ds| ≤ R) (hdwz : |dw-dz| ≤ W)
    (hAB : |A-B| ≤ W) :
    |2 * |Λ| * Real.exp A*(dr+r*dw)-2 * |Λ| * Real.exp B*(ds+s*dz)| ≤
      10*k^4*(R+W+P) := by
  have hk0 : 0 ≤ k := by linarith
  have hk12 : k ≤ k^2 := by nlinarith
  have hk24 : k^2 ≤ k^4 := by
    have h1 : 1 ≤ k^2 := by nlinarith
    nlinarith [sq_nonneg (k^2-1)]
  have hk34 : k^3 ≤ k^4 := by
    calc k^3 = k^3*1 := by ring
      _ ≤ k^3*k := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = k^4 := by ring
  have hB' : |Real.exp B| ≤ k := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (le_abs_self B)).trans hB
  have hexp : |Real.exp A-Real.exp B| ≤ k*W :=
    (gtCt14L_expDifference hA hB).trans (mul_le_mul_of_nonneg_left hAB hk0)
  have hp : |(dr+r*dw)-(ds+s*dz)| ≤ R+k*R+k*W := by
    have he : (dr+r*dw)-(ds+s*dz)=(dr-ds)+(r*dw-s*dz) := by ring
    rw [he]
    calc _ ≤ |dr-ds| + |r*dw-s*dz| := abs_add_le _ _
      _ ≤ R+(|dw| * |r-s| + |s| * |dw-dz|) := by
        have ht := gtCt14Uniqueness_productDifference dw r dz s
        simpa only [mul_comm dw r,mul_comm dz s] using add_le_add hdr ht
      _ ≤ R+(k*R+k*W) := by gcongr
      _ = _ := by ring
  have hj : |dr+r*dw| ≤ R+k+k^2 := by
    have hdr' : |dr| ≤ R+k := by
      calc |dr| ≤ |dr-ds| + |ds| := by simpa using abs_add_le (dr-ds) ds
        _ ≤ R+k := add_le_add hdr hds
    calc _ ≤ |dr| + |r| * |dw| := by simpa only [abs_mul] using abs_add_le dr (r*dw)
      _ ≤ (R+k)+k*k := by gcongr
      _ = _ := by ring
  -- Split with the bounded second derivative expression ds+s*dz instead:
  -- use the symmetric product expansion to keep the unbounded dr out of the coefficient.
  have hj' : |ds+s*dw| ≤ k+k^2 := by
    calc _ ≤ |ds| + |s| * |dw| := by simpa only [abs_mul] using abs_add_le ds (s*dw)
      _ ≤ k+k*k := by gcongr
      _ = _ := by ring
  have he : Real.exp A*(dr+r*dw)-Real.exp B*(ds+s*dz)=
      Real.exp A*((dr-ds)+(r-s)*dw)+
        (Real.exp A-Real.exp B)*(ds+s*dw)+Real.exp B*s*(dw-dz) := by ring
  have hA' : |Real.exp A| ≤ k := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (le_abs_self A)).trans hA
  have hi : |(dr-ds)+(r-s)*dw| ≤ R+R*k := by
    calc _ ≤ |dr-ds| + |r-s| * |dw| := by simpa only [abs_mul] using abs_add_le (dr-ds) ((r-s)*dw)
      _ ≤ R+R*k := by gcongr
  have hinner : |Real.exp A*(dr+r*dw)-Real.exp B*(ds+s*dz)| ≤
      k*(R+R*k)+(k*W)*(k+k^2)+k*k*W := by
    rw [he]
    calc _ ≤ |Real.exp A*((dr-ds)+(r-s)*dw)| + 
        |(Real.exp A-Real.exp B)*(ds+s*dw)| + |Real.exp B*s*(dw-dz)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |Real.exp A| * |(dr-ds)+(r-s)*dw| + 
        |Real.exp A-Real.exp B| * |ds+s*dw| + |Real.exp B| * |s| * |dw-dz| := by
          simp only [abs_mul]
      _ ≤ _ := by gcongr
  have hout : |2 * |Λ| * Real.exp A*(dr+r*dw)-2 * |Λ| * Real.exp B*(ds+s*dz)| ≤
      2*k*(k*(R+R*k)+(k*W)*(k+k^2)+k*k*W) := by
    rw [show 2 * |Λ| * Real.exp A*(dr+r*dw)-2 * |Λ| * Real.exp B*(ds+s*dz)=
      2 * |Λ| * (Real.exp A*(dr+r*dw)-Real.exp B*(ds+s*dz)) by ring,
      abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_abs]
    gcongr
  calc _ ≤ 2*k*(k*(R+R*k)+(k*W)*(k+k^2)+k*k*W) := hout
    _ = 2*k^2*R+2*k^3*R+4*k^3*W+2*k^4*W := by ring
    _ ≤ 2*k^4*R+2*k^4*R+4*k^4*W+2*k^4*W := by gcongr
    _ ≤ 10*k^4*(R+W+P) := by
      nlinarith [mul_nonneg (pow_nonneg hk0 4) hR,
        mul_nonneg (pow_nonneg hk0 4) hW,mul_nonneg (pow_nonneg hk0 4) hP]

end CriticalCollapse.GtMisc
