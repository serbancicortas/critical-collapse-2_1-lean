module

public import CriticalCollapse.Proofs.RiiEps.PairedProducts

@[expose] public section

namespace CriticalCollapse.RiiEps

private theorem weighted_cubic_split {a b l m g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    g*(l*a+(l+m)*b)*(a+b)^2 ≤
      2*g*l*a^3+3*(l+m)*a^2*b+3*g*(l+m)*b^3 := by
  have hs : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
  have hcross : 2*a*b^2 ≤ a^2*b+b^3 := by
    nlinarith only [mul_nonneg hb (sq_nonneg (a-b))]
  calc
    _ ≤ g*(l*a+(l+m)*b)*(2*a^2+2*b^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2*g*l*a^3 + 2*g*(l+m)*a^2*b + 2*g*l*(a*b^2) +
        2*g*(l+m)*b^3 := by ring
    _ ≤ 2*g*l*a^3 + (g*(3*l+2*m))*a^2*b + g*(3*l+2*m)*b^3 := by
      have h := mul_le_mul_of_nonneg_left hcross (mul_nonneg hg hl)
      nlinarith only [h]
    _ ≤ _ := by
      have hsum : 3*l+2*m ≤ 3*(l+m) := by linarith
      have hcap : g*(3*l+2*m) ≤ 3*l+2*m := by
        simpa using (mul_le_mul_of_nonneg_right hg1 (show 0 ≤ 3*l+2*m by positivity))
      have hmix := mul_le_mul_of_nonneg_right (hcap.trans hsum) (show 0 ≤ a^2*b by positivity)
      have hout := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum hg) (show 0 ≤ b^3 by positivity)
      nlinarith only [hmix,hout]

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.5): the cubic source keeps the
outgoing loss off the pure incoming term. Its mixed term is bounded
by the J2 weight because the radius-squared lapse factor is capped. -/
theorem retained_cubic_split
    {a b l m g C eps c ce p pe : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ l) (hm : 0 ≤ m)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hC : 0 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hc : |c| ≤ C*g) (hce : |ce| ≤ C*g)
    (hp : |p| ≤ C*(a+b)) (hpe : |pe| ≤ C*(a+b))
    (hdc : |ce-c| ≤ C*eps*l*g)
    (hdp : |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b)) :
    |ce*pe^3-(1-eps)*c*p^3| ≤
      24*C^4*eps*(l*a^3+(l+m)*a^2*b+g*(l+m)*b^3) := by
  have hl0 : 0 ≤ l := by linarith
  have hbase : g*l*(a+b)^3 ≤
      2*g*l*a^3+3*(l+m)*a^2*b+3*g*(l+m)*b^3 := by
    have hy := weighted_cubic_split ha hb hl0 hm hg hg1
    calc
      _ = g*(l*a+l*b)*(a+b)^2 := by ring
      _ ≤ g*(l*a+(l+m)*b)*(a+b)^2 := by gcongr; linarith
      _ ≤ _ := hy
  have hk0 : 0 ≤ 1-eps := by linarith
  have hk2 : 0 ≤ 2-eps := by linarith
  have hn : |(1-eps)^3-(1-eps)| ≤ 2*eps := by
    rw [show (1-eps)^3-(1-eps) = -(eps*(1-eps)*(2-eps)) by ring]
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ eps*(1-eps)*(2-eps))]
    calc
      _ ≤ eps*1*2 := by
        gcongr <;> linarith
      _ = _ := by ring
  have hk : |(1-eps)*p| ≤ C*(a+b) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-eps ≤ 1) (abs_nonneg _)).trans
      (by simpa using hp)
  have hpow := paired_scalar_power he0 he1 hpe hp hdp 3
  norm_num at hpow
  have hA := weighted_cubic_split ha hb hl0 hm hg hg1
  have hsmall : g*l*a^3 ≤ l*a^3 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hg1 (show 0 ≤ l*a^3 by positivity)
  calc
    _ = |ce*(pe^3-((1-eps)*p)^3)+(ce-c)*((1-eps)*p)^3+
        ((1-eps)^3-(1-eps))*c*p^3| := by congr 1; ring
    _ ≤ |ce| *|pe^3-((1-eps)*p)^3|+ |ce-c| *|(1-eps)*p|^3+
        |(1-eps)^3-(1-eps)| *|c| *|p|^3 := by
      have ht := (abs_add_le _ (((1-eps)^3-(1-eps))*c*p^3)).trans
        (add_le_add (abs_add_le (ce*(pe^3-((1-eps)*p)^3))
          ((ce-c)*((1-eps)*p)^3)) le_rfl)
      simpa only [abs_mul,abs_pow] using ht
    _ ≤ (C*g)*(C*eps*(l*a+(l+m)*b)*3*(C*(a+b))^2)+
        (C*eps*l*g)*(C*(a+b))^3+(2*eps)*(C*g)*(C*(a+b))^3 := by gcongr
    _ ≤ C^4*eps*(3*(g*(l*a+(l+m)*b)*(a+b)^2)+3*(g*l*(a+b)^3)) := by
      have h := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ 2*C^4*eps*g*(a+b)^3 by positivity)
      nlinarith only [h]
    _ ≤ 24*C^4*eps*(l*a^3+(l+m)*a^2*b+g*(l+m)*b^3) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : 0 ≤ (3 : ℝ)))
        (mul_le_mul_of_nonneg_left hbase (by norm_num : 0 ≤ (3 : ℝ)))
      have hmajor : 3*(g*(l*a+(l+m)*b)*(a+b)^2)+3*(g*l*(a+b)^3) ≤
          24*(l*a^3+(l+m)*a^2*b+g*(l+m)*b^3) := by
        nlinarith only [h,hsmall,show 0 ≤ l*a^3 by positivity,
          show 0 ≤ (l+m)*a^2*b by positivity,show 0 ≤ g*(l+m)*b^3 by positivity]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hmajor (show 0 ≤ C^4*eps by positivity)

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.5): both linear products
in the paired scalar forcing keep the outgoing loss on the
outgoing scalar weight. This applies to the inverse-radius-squared
factor and the lapse factor. -/
theorem retained_linear_split
    {a b l m C eps c ce p pe : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hce : |ce| ≤ C*a^2) (hp : |p| ≤ C*(a+b))
    (hdc : |ce-c| ≤ C*eps*l*a^2)
    (hdp : |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b)) :
    |ce*pe-(1-eps)*c*p| ≤ 2*C^2*eps*(l*a^3+(l+m)*a^2*b) := by
  have hk : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  calc
    _ = |ce*(pe-(1-eps)*p)+(1-eps)*(ce-c)*p| := by congr 1; ring
    _ ≤ |ce| *|pe-(1-eps)*p|+ |1-eps| *|ce-c| *|p| := by
      simpa only [abs_mul] using abs_add_le (ce*(pe-(1-eps)*p)) ((1-eps)*(ce-c)*p)
    _ ≤ (C*a^2)*(C*eps*(l*a+(l+m)*b))+1*(C*eps*l*a^2)*(C*(a+b)) := by gcongr
    _ ≤ _ := by
      nlinarith only [show 0 ≤ C^2*eps*m*a^2*b by positivity]

/-- RIIE1-D2SHARP (RR-63D-64C1 §§3.2–3.5): the paired numerator
of the inverse-square-radius term has the incoming and outgoing
losses in their respective weights. -/
theorem retained_numerator_split
    {a b l m C eps ru rue p pe N Ne : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hC : 1 ≤ C) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hru : |ru| ≤ C) (hrue : |rue| ≤ C)
    (hp : |p| ≤ C*(a+b)) (hN : |N| ≤ C*a)
    (hdu : |rue-ru| ≤ C*eps*l)
    (hdp : |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b))
    (hdN : |Ne-(1-eps)*N| ≤ C*eps*l*a) :
    |ru*p+N| ≤ 2*C^2*(a+b) ∧
    |rue*pe+Ne-(1-eps)*(ru*p+N)| ≤ 3*C^2*eps*(l*a+(l+m)*b) := by
  have hC0 : 0 ≤ C := by linarith
  have hC2 : C ≤ C^2 := by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]
  have hk : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  constructor
  · calc
      _ ≤ |ru| *|p|+ |N| := by simpa only [abs_mul] using abs_add_le (ru*p) N
      _ ≤ C*(C*(a+b))+C*a := by gcongr
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right hC2 ha, show 0 ≤ C^2*b by positivity]
  · calc
      _ = |rue*(pe-(1-eps)*p)+(1-eps)*(rue-ru)*p+(Ne-(1-eps)*N)| := by congr 1; ring
      _ ≤ |rue| *|pe-(1-eps)*p|+ |1-eps| *|rue-ru| *|p|+ |Ne-(1-eps)*N| := by
        have h := (abs_add_le _ (Ne-(1-eps)*N)).trans (add_le_add (abs_add_le
          (rue*(pe-(1-eps)*p)) ((1-eps)*(rue-ru)*p)) le_rfl)
        simpa only [abs_mul] using h
      _ ≤ C*(C*eps*(l*a+(l+m)*b))+1*(C*eps*l)*(C*(a+b))+C*eps*l*a := by gcongr
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right hC2 (show 0 ≤ eps*l*a by positivity),
          show 0 ≤ C^2*eps*m*b by positivity, show 0 ≤ C^2*eps*l*b by positivity]

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.5): the complete paired
inhomogeneous source is bounded by the retained J1, J2 and J3
weights and the two coefficient differences against the background
second radial derivative. The latter are left separate for their
distinct incoming-radius and lapse moments. -/
theorem retained_source_split
    {a b l m g C eps L r re ru rue p pe N Ne gamma gammaE Q dU dL : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 1 ≤ l) (hm : 0 ≤ m)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hru : |ru| ≤ C) (hrue : |rue| ≤ C)
    (hp : |p| ≤ C*(a+b)) (hpe : |pe| ≤ C*(a+b)) (hN : |N| ≤ C*a)
    (hdu : |rue-ru| ≤ C*eps*l)
    (hdp : |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b))
    (hdN : |Ne-(1-eps)*N| ≤ C*eps*l*a)
    (hinv : |(re^2)⁻¹| ≤ C*a^2) (hdinv : |(re^2)⁻¹-(r^2)⁻¹| ≤ C*eps*l*a^2)
    (hGamma : |gammaE| ≤ C*a^2) (hdGamma : |gammaE-gamma| ≤ C*eps*l*a^2)
    (hcoef : |gamma*r^2| ≤ C*g) (hcoefE : |gammaE*re^2| ≤ C*g)
    (hdcoef : |gammaE*re^2-gamma*r^2| ≤ C*eps*l*g)
    (hU : |rue/(2*re)-ru/(2*r)| ≤ dU)
    (hL : |gammaE*re-gamma*r| ≤ dL) :
    let force := fun (r ru gamma p N : ℝ) =>
      3/4*((r^2)⁻¹*(ru*p+N))-(3*L/4)*(gamma*p)-(L/2)*(gamma*r^2*p^3)
    let coeff := fun (r ru gamma : ℝ) => ru/(2*r)+L*gamma*r
    |force re rue gammaE pe Ne-(1-eps)*force r ru gamma p N-
      (1-eps)*(coeff re rue gammaE-coeff r ru gamma)*Q| ≤
      24*(1+|L|)*C^4*eps*(l*a^3+(l+m)*a^2*b+g*(l+m)*b^3)+(dU+|L| *dL)*|Q| := by
  intro force coeff
  have hl0 : 0 ≤ l := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hC2 : C ≤ C^2 := by nlinarith only [mul_nonneg hC0 (sub_nonneg.mpr hC)]
  have hC4 : C^2 ≤ C^4 := pow_le_pow_right₀ hC (by norm_num)
  have hC3 : C ≤ 3*C^2 := by nlinarith only [hC2,sq_nonneg C]
  obtain ⟨hBg,hDelta⟩ :=
    retained_numerator_split ha hb hl0 hm hC he0 he1 hru hrue hp hN hdu hdp hdN
  have h1 := retained_linear_split ha hb hl0 hm (show 0 ≤ 3*C^2 by positivity) he0 he1
    (hinv.trans (by gcongr)) (hBg.trans (by gcongr; linarith [sq_nonneg C]))
    (hdinv.trans (by gcongr)) hDelta
  have h2 := retained_linear_split ha hb hl0 hm hC0 he0 he1 hGamma hp hdGamma hdp
  have h3 := retained_cubic_split ha hb hl hm hg hg1 hC0 he0 he1 hcoef hcoefE hp hpe hdcoef hdp
  have hk : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  have hCoeff : |coeff re rue gammaE-coeff r ru gamma| ≤ dU+|L| *dL := by
    calc
      _ = |(rue/(2*re)-ru/(2*r))+L*(gammaE*re-gamma*r)| := by
        congr 1
        dsimp [coeff]
        ring
      _ ≤ |rue/(2*re)-ru/(2*r)|+|L| * |gammaE*re-gamma*r| := by
        simpa only [abs_mul] using
          abs_add_le (rue/(2*re)-ru/(2*r)) (L*(gammaE*re-gamma*r))
      _ ≤ _ := by gcongr
  let X := (re^2)⁻¹*(rue*pe+Ne)-(1-eps)*(r^2)⁻¹*(ru*p+N)
  let Y := gammaE*pe-(1-eps)*gamma*p
  let Z := gammaE*re^2*pe^3-(1-eps)*(gamma*r^2)*p^3
  have hX : |X| ≤ 2*(3*C^2)^2*eps*(l*a^3+(l+m)*a^2*b) := by
    simpa [X,mul_assoc] using h1
  have hY : |Y| ≤ 2*C^2*eps*(l*a^3+(l+m)*a^2*b) := by
    simpa [Y,mul_assoc] using h2
  let P := l*a^3+(l+m)*a^2*b
  let T := g*(l+m)*b^3
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsum : (3/4)*(2*(3*C^2)^2*eps*P)+(3*|L|/4)*(2*C^2*eps*P)+
      (|L|/2)*(24*C^4*eps*(P+T)) ≤ 24*(1+|L|)*C^4*eps*(P+T) := by
    have hh := mul_le_mul_of_nonneg_right hC4 (show 0 ≤ |L| *eps*P by positivity)
    nlinarith only [hh,show 0 ≤ C^4*eps*P by positivity,show 0 ≤ C^4*eps*T by positivity,
      show 0 ≤ |L| *C^4*eps*P by positivity,show 0 ≤ |L| *C^4*eps*T by positivity]
  calc
    _ = |(3/4)*X-(3*L/4)*Y-(L/2)*Z-(1-eps)*(coeff re rue gammaE-coeff r ru gamma)*Q| := by
      congr 1
      dsimp [force,X,Y,Z]
      ring
    _ ≤ (3/4)*|X| +(3*|L|/4)*|Y| +(|L|/2)*|Z| +
        |1-eps| * |coeff re rue gammaE-coeff r ru gamma| * |Q| := by
      have h := (abs_sub _ ((1-eps)*(coeff re rue gammaE-coeff r ru gamma)*Q)).trans
        (add_le_add ((abs_sub _ ((L/2)*Z)).trans
          (add_le_add (abs_sub ((3/4)*X) ((3*L/4)*Y)) le_rfl)) le_rfl)
      simpa only [abs_mul,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ)),abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
        using h
    _ ≤ (3/4)*(2*(3*C^2)^2*eps*P)+(3*|L|/4)*(2*C^2*eps*P)+
        (|L|/2)*(24*C^4*eps*(P+T))+1*(dU+|L| *dL)*|Q| := by
      gcongr
    _ ≤ _ := by
      rw [one_mul]
      exact add_le_add hsum le_rfl

end CriticalCollapse.RiiEps
