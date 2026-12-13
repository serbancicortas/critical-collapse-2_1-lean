module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialCoefficient
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedRefinedForcing. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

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

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedSourceForcingWeights. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- In review C-AQ, the linear and cubic scalar forcing terms produce the
three retained moment weights, with the outgoing loss confined to J₂ and J₃. -/
theorem retained_source_forcing_weights
    {n U W h loss outLoss C eps L r re ru rue p pe N Ne gamma gammaE : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (hC : 1 ≤ C)
    (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let Y := W^(2*n-1)
    let a := U^(-(1 : ℝ))
    let b := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/U^h)
    let l := U^(-loss)
    let m := l*W^(-outLoss)
    let g := min 1 (U^h/Y)
    |ru| ≤ C → |rue| ≤ C →
    |p| ≤ C*(a+b) → |pe| ≤ C*(a+b) → |N| ≤ C*a →
    |rue-ru| ≤ C*eps*l →
    |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b) →
    |Ne-(1-eps)*N| ≤ C*eps*l*a →
    |(re^2)⁻¹| ≤ C*a^2 →
    |(re^2)⁻¹-(r^2)⁻¹| ≤ C*eps*l*a^2 →
    |gammaE| ≤ C*a^2 → |gammaE-gamma| ≤ C*eps*l*a^2 →
    |gamma*r^2| ≤ C*g → |gammaE*re^2| ≤ C*g →
    |gammaE*re^2-gamma*r^2| ≤ C*eps*l*g →
    let force := fun (r ru gamma p N : ℝ) =>
      -(3*L/4)*gamma*p-(L/2)*gamma*r^2*p^3+3*(ru*p+N)/(4*r^2)
    |force re rue gammaE pe Ne-(1-eps)*force r ru gamma p N| ≤
      48*(1+|L|)*C^4*eps*(U^(-3-loss)+W^(-outLoss)*(W^(-n)*
        (U^(-5/2-loss)*min 1 (Y/U^h)))+
        W^(-outLoss)*(W^(-3*n)*U^(-3/2-loss)*g*(min 1 (Y/U^h))^3)) := by
  intro Y a b l m g hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hgre' force
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hcap : 0 ≤ min 1 (Y/U^h) := le_min zero_le_one (by dsimp only [Y]; positivity)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hl : 1 ≤ l := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU₁ (neg_nonpos.mpr hloss)
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hgg : 0 ≤ g := le_min zero_le_one (by dsimp only [Y]; positivity)
  have hg₁ : g ≤ 1 := min_le_left _ _
  have hm₁ : l ≤ m := by
    have hh := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hW hW₁ (neg_nonpos.mpr hout)
    simpa only [one_mul,mul_one,m] using mul_le_mul_of_nonneg_left hh hl₀
  have hsplit := retained_source_split (L := L) (Q := 0) (dU := _) (dL := _)
    ha hb hl hm hgg hg₁ hC he₀ he₁ hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hgre'
    (le_refl |rue/(2*re)-ru/(2*r)|) (le_refl |gammaE*re-gamma*r|)
  dsimp only at hsplit
  simp only [mul_zero,sub_zero,abs_zero,add_zero] at hsplit
  have hforce (z v G P A : ℝ) : force z v G P A =
      3/4*((z^2)⁻¹*(v*P+A))-(3*L/4)*(G*P)-(L/2)*(G*z^2*P^3) := by
    dsimp only [force]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hforce re,hforce r]
  refine hsplit.trans ?_
  let t := min 1 (Y/U^h)
  have hpure : l*a^3 = U^(-3-loss) := by
    dsimp only [l,a]
    rw [← Real.rpow_mul_natCast hU.le,← Real.rpow_add hU]
    congr 1
    push_cast
    ring
  have hmixed : m*a^2*b =
      W^(-outLoss)*(W^(-n)*(U^(-5/2-loss)*t)) := by
    dsimp only [m,l,a,b,t]
    rw [← Real.rpow_mul_natCast hU.le]
    have hs : U^(-loss)*U^(-(1 : ℝ)*(2 : ℕ))*U^(-(1/2 : ℝ)) = U^(-5/2-loss) := by
      rw [← Real.rpow_add hU,← Real.rpow_add hU]
      congr 1
      push_cast
      ring
    rw [← hs]
    ring
  have hcubic : g*m*b^3 = W^(-outLoss)*(W^(-3*n)*U^(-3/2-loss)*g*t^3) := by
    dsimp only [m,l,b,t]
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hW.le,← Real.rpow_mul_natCast hU.le]
    have hw : -n*(3 : ℕ) = -3*n := by push_cast; ring
    have hu : (-loss)+(-(1/2 : ℝ))*(3 : ℕ) = -3/2-loss := by push_cast; ring
    rw [← hu,Real.rpow_add hU,← hw]
    ring
  calc
    _ ≤ 24*(1+|L|)*C^4*eps*(2*(l*a^3)+2*(m*a^2*b)+2*(g*m*b^3)) := by
      have hPure : l*a^3 ≤ 2*(l*a^3) := by
        linarith only [show 0 ≤ l*a^3 by positivity]
      have hMix := mul_le_mul_of_nonneg_right
        (show l+m ≤ 2*m by linarith only [hm₁]) (show 0 ≤ a^2*b by positivity)
      have hCube := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show l+m ≤ 2*m by linarith only [hm₁]) hgg)
        (show 0 ≤ b^3 by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hPure,hMix,hCube]
    _ = _ := by rw [hpure,hmixed,hcubic]; ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedRadiusLapseSetup. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4): the inverse-square radius
difference retains the full gain of the relative radius error.
This estimates the incoming-loss coefficient of the first linear term. -/
theorem retained_inverse_radius_squared {s C a loss eps r re : ℝ}
    (hs : 0 < s) (hC : 1 ≤ C) (heps : 0 ≤ eps)
    (hr : s/C ≤ r) (hre : s/C ≤ re) (hrMax : r ≤ C*s) (hreMax : re ≤ C*s)
    (hd : |re-r| ≤ C*eps*s^(a+2-loss)) :
    |(re^2)⁻¹| ≤ C^2*s^(-(2 : ℝ)) ∧
      |(re^2)⁻¹-(r^2)⁻¹| ≤ 2*C^6*eps*s^(a-1-loss) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hmin : 0 < s/C := div_pos hs hC0
  have hr0 : 0 < r := hmin.trans_le hr
  have hre0 : 0 < re := hmin.trans_le hre
  have hden : (s/C)^4 ≤ re^2*r^2 := by
    calc
      _ = (s/C)^2*(s/C)^2 := by ring
      _ ≤ _ := by gcongr
  have hnum : |(r-re)*(r+re)| ≤ 2*C^2*eps*s^(a+2-loss)*s := by
    rw [abs_mul,abs_of_pos (add_pos hr0 hre0),abs_sub_comm r re]
    calc
      _ ≤ (C*eps*s^(a+2-loss))*(C*s+C*s) := by gcongr
      _ = _ := by ring
  constructor
  · rw [abs_of_nonneg (by positivity),Real.rpow_neg hs.le,Real.rpow_two]
    calc
      _ ≤ ((s/C)^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hmin.le hre 2)
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  · calc
      _ = |(r-re)*(r+re)|/(re^2*r^2) := by
        have hid : (re^2)⁻¹-(r^2)⁻¹ = (r-re)*(r+re)/(re^2*r^2) := by
          field_simp [hr0.ne',hre0.ne']
          ring
        rw [hid,abs_div,abs_of_pos (by positivity : 0 < re^2*r^2)]
      _ ≤ (2*C^2*eps*s^(a+2-loss)*s)/((s/C)^4) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = _ := by
        rw [show a+2-loss = (a-1-loss)+3 by ring,Real.rpow_add hs]
        rw [show s^(3 : ℝ) = s^3 by norm_num]
        field_simp [hs.ne',hC0.ne']

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4): the two radius-squared
lapse factors are capped and their difference carries only the
incoming loss. The cap comes from the background lapse bound. -/
theorem retained_capped_radius_lapse {s C a loss eps cap r re g ge : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (ha : -1 ≤ a)
    (he0 : 0 ≤ eps) (hc : 0 ≤ cap)
    (hr : |r| ≤ C*s) (hre : |re| ≤ C*s) (hg : |g| *s^2 ≤ C*cap)
    (hd : |re-r| ≤ C*eps*s^(a+2-loss))
    (hgd : |ge-g| ≤ C*eps*s^(-loss)*|g|)
    (hsize : |ge| ≤ C*|g|) :
    |g*r^2| ≤ C^5*cap ∧ |ge*re^2| ≤ C^5*cap ∧
      |ge*re^2-g*r^2| ≤ 3*C^5*eps*s^(-loss)*cap := by
  have hC0 : 0 ≤ C := by linarith
  have hC35 : C^3 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  have hC45 : C^4 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num)
  have hR : |re-r| ≤ C*eps*s^(-loss)*s := by
    apply hd.trans
    calc
      _ ≤ C*eps*s^(1-loss) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)) (by positivity)
      _ = _ := by
        rw [show 1-loss = -loss+1 by ring,Real.rpow_add_one hs.ne']
        ring
  have hE : |ge| *s^2 ≤ C^2*cap := by
    calc
      _ ≤ (C*|g|)*s^2 := by gcongr
      _ ≤ _ := by
        simpa only [mul_assoc,pow_two] using mul_le_mul_of_nonneg_left hg hC0
  have hP2 : |re^2-r^2| ≤ 2*C^2*eps*s^(-loss)*s^2 := by
    rw [show re^2-r^2 = (re-r)*(re+r) by ring,abs_mul]
    calc
      _ ≤ (C*eps*s^(-loss)*s)*(|re|+ |r|) := by
        gcongr
        exact abs_add_le re r
      _ ≤ (C*eps*s^(-loss)*s)*(C*s+C*s) := by gcongr
      _ = _ := by ring
  have hbase : |g*r^2| ≤ C^3*cap := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |g| *(C*s)^2 := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ C^2 by positivity)
        nlinarith only [hh]
  have hpert : |ge*re^2| ≤ C^4*cap := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |ge| *(C*s)^2 := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hE (show 0 ≤ C^2 by positivity)
        nlinarith only [hh]
  refine ⟨hbase.trans (mul_le_mul_of_nonneg_right hC35 hc),
    hpert.trans (mul_le_mul_of_nonneg_right hC45 hc),?_⟩
  calc
    _ = |(ge-g)*re^2+g*(re^2-r^2)| := by congr 1; ring
    _ ≤ |ge-g| * |re|^2+ |g| * |re^2-r^2| := by
      rw [← abs_pow,← abs_mul,← abs_mul]
      exact abs_add_le ((ge-g)*re^2) (g*(re^2-r^2))
    _ ≤ (C*eps*s^(-loss)*|g|)*(C*s)^2+ |g| *(2*C^2*eps*s^(-loss)*s^2) := by gcongr
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ C^3*eps*s^(-loss) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*C^2*eps*s^(-loss) by positivity)
      have h3 := mul_le_mul_of_nonneg_right hC45 (show 0 ≤ eps*s^(-loss)*cap by positivity)
      have h4 := mul_le_mul_of_nonneg_right hC35 (show 0 ≤ eps*s^(-loss)*cap by positivity)
      nlinarith only [h1,h2,h3,h4]

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Forcing. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.RiiEps.FirstStripD2

open RiiEps

/-- The scaling of the linear and cubic terms recovers the same forcing moment with
three additional incoming losses. The outgoing loss stays on its original two terms. -/
theorem d2sharp_scaled_forcing
    {n s W h loss outLoss τ B ε L r re ru rue p pe N Ne γ γe : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (hτ : 0 ≤ τ) (hB : 1 ≤ B)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let Y := W^(2*n-1)
    let a := s^(-(1 : ℝ))
    let b := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/s^h)
    let l := s^(-loss)
    let m := l*W^(-outLoss)
    let g := min 1 (s^h/Y)
    let ρ := s^τ
    |ru| ≤ B → |rue| ≤ B →
    |ρ*p| ≤ B*(a+b) → |ρ*pe| ≤ B*(a+b) → |ρ*N| ≤ B*a →
    |rue-ru| ≤ B*ε*l →
    |ρ*pe-(1-ε)*(ρ*p)| ≤ B*ε*(l*a+(l+m)*b) →
    |ρ*Ne-(1-ε)*(ρ*N)| ≤ B*ε*l*a →
    |(re^2)⁻¹| ≤ B*a^2 → |(re^2)⁻¹-(r^2)⁻¹| ≤ B*ε*l*a^2 →
    |γe| ≤ B*a^2 → |γe-γ| ≤ B*ε*l*a^2 →
    |γ*r^2| ≤ B*g → |γe*re^2| ≤ B*g → |γe*re^2-γ*r^2| ≤ B*ε*l*g →
    let F := fun (r du γ p q : ℝ) =>
      -(3*L/4)*γ*p-(L/2)*γ*r^2*p^3+3*(du*p+q)/(4*r^2)
    let d := loss+3*τ
    |F re rue γe pe Ne-(1-ε)*F r ru γ p N| ≤
      48*(1+|L|)*B^4*ε*(s^(-3-d)+W^(-outLoss)*(W^(-n)*
        (s^(-5/2-d)*min 1 (Y/s^h)))+
        W^(-outLoss)*(W^(-3*n)*s^(-3/2-d)*g*(min 1 (Y/s^h))^3)) := by
  intro Y a b l m g ρ hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hdgre F d
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hs _
  have hρ1 : ρ^2 ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ hρ.le (Real.rpow_le_one hs.le hs1 hτ) 2
  have hfac (x : ℝ) : ((x/ρ)^2)⁻¹ = ρ^2*(x^2)⁻¹ := by
    rw [div_pow,inv_div,div_eq_mul_inv]
  have hbound {x P : ℝ} (hp : |x| ≤ P) : |ρ^2*x| ≤ P := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg x)).trans_eq (one_mul _)).trans hp
  have hi' : |((re/ρ)^2)⁻¹| ≤ B*a^2 := by rw [hfac]; exact hbound hi
  have hdi' : |((re/ρ)^2)⁻¹-((r/ρ)^2)⁻¹| ≤ B*ε*l*a^2 := by
    rw [hfac,hfac,← mul_sub]
    exact hbound hdi
  have hg' : |ρ^2*γe| ≤ B*a^2 := hbound hg
  have hdg' : |ρ^2*γe-ρ^2*γ| ≤ B*ε*l*a^2 := by rw [← mul_sub]; exact hbound hdg
  have hprod (G R : ℝ) : (ρ^2*G)*(R/ρ)^2 = G*R^2 := by
    rw [div_pow]
    field_simp [hρ.ne']
  have h' := retained_source_forcing_weights (L := L) (h := h)
    hs hs1 hW hW1 hloss hout hB hε.1 hε.2
    hru hrue hp hpe hN hdu hdp hdN hi' hdi' hg' hdg'
    (by rwa [hprod]) (by rwa [hprod]) (by rwa [hprod,hprod])
  change |F (re/ρ) rue (ρ^2*γe) (ρ*pe) (ρ*Ne) -
    (1-ε)*F (r/ρ) ru (ρ^2*γ) (ρ*p) (ρ*N)| ≤ _ at h'
  have hF (R U G P Q : ℝ) : F (R/ρ) U (ρ^2*G) (ρ*P) (ρ*Q) = ρ^3*F R U G P Q := by
    dsimp [F]
    by_cases hR : R = 0
    · simp [hR]
      ring
    · field_simp [hR,hρ.ne']
  rw [hF,hF,show ρ^3*F re rue γe pe Ne-(1-ε)*(ρ^3*F r ru γ p N) =
    ρ^3*(F re rue γe pe Ne-(1-ε)*F r ru γ p N) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ^3)] at h'
  have hShift (q : ℝ) : ρ^3*s^(q-d) = s^(q-loss) := by
    dsimp [ρ,d]
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
    congr 1
    norm_num
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos hρ 3)).mp
  refine h'.trans_eq ?_
  dsimp only [g,Y]
  rw [show s ^ (-3 - loss) = ρ^3*s^(-3-d) from (hShift (-3)).symm,
    show s ^ (-5/2-loss) = ρ^3*s^(-5/2-d) from (hShift (-5/2)).symm,
    show s ^ (-3/2-loss) = ρ^3*s^(-3/2-d) from (hShift (-3/2)).symm]
  ring

/-- The polynomial form used in the retained moment estimates is the physical
second radial Bondi source. -/
theorem d2sharp_source_formula
    (L : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    let γ := Model2.renormLapse D Ω r z
    let p := O2Chain.bondiRadial D r φ z
    let N := partialU D φ z
    let du := partialU D r z
    O2Chain.bondiSecondSource L D Ω r φ z =
      -(3*L/4)*γ*p-(L/2)*γ*(r z)^2*p^3+3*(du*p+N)/(4*(r z)^2) := by
  intro γ p N du
  change -p*((3*L/4)*γ+(L/2)*γ*(r z)^2*p^2-du/(2*(r z)^2))+
    (du*p+N)/(4*(r z)^2)+N/(2*(r z)^2) = _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The first-strip relative radius and lapse estimates give the two linear
coefficients and the capped cubic coefficient of the forcing in review C-AQ. -/
theorem d2sharp_primary_forcing {n U W a loss outLoss τ B eps L r re ru rue p pe N Ne g ge : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (ha : -1 ≤ a) (hτ : 0 ≤ τ)
    (hB : 1 ≤ B) (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let h := a+2
    let X := U^h
    let Y := W^(2*n-1)
    let l := U^(-loss)
    let m := l*W^(-outLoss)
    let cap := min 1 (X/Y)
    let A := U^(-(1 : ℝ))
    let Z := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/X)
    let ρ := U^τ
    U/B ≤ r → U/B ≤ re → |r| ≤ B*U → |re| ≤ B*U →
    |re-r| ≤ B*eps*U^(a+2-loss) →
    |ru| ≤ B → |rue| ≤ B →
    |rue-ru| ≤ B*eps*U^(2-loss) →
    |g| * U^2 ≤ B*cap → |ge| ≤ B*|g| →
    |ge-g| ≤ B*eps*l*|g| →
    |ρ*p| ≤ B*(A+Z) → |ρ*pe| ≤ B*(A+Z) → |ρ*N| ≤ B*A →
    |ρ*pe-(1-eps)*(ρ*p)| ≤ B*eps*(l*A+(l+m)*Z) →
    |ρ*Ne-(1-eps)*(ρ*N)| ≤ B*eps*l*A →
    let F := fun (r ru gamma p N : ℝ) =>
      -(3*L/4)*gamma*p-(L/2)*gamma*r^2*p^3+3*(ru*p+N)/(4*r^2)
    let C := 3*B^6
    let d := loss+3*τ
    |F re rue ge pe Ne-(1-eps)*F r ru g p N| ≤
      48*(1+|L|)*C^4*eps*(U^(-3-d)+W^(-outLoss)*(W^(-n)*
        (U^(-5/2-d)*min 1 (Y/X)))+
        W^(-outLoss)*(W^(-3*n)*U^(-3/2-d)*cap*(min 1 (Y/X))^3)) := by
  intro h X Y l m cap A Z ρ hr hre hrMax hreMax hRadius hru hrue hdu hCap hg hGamma
    hp hpe hN hdp hdN F C d
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC₀ : 1 ≤ C := calc
    _ ≤ B := hB
    _ ≤ B^6 := le_self_pow₀ hB (by norm_num)
    _ ≤ C := by dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity]
  have hpower (k : ℕ) (hk : k ≤ 6) : B^k ≤ B^6 := pow_le_pow_right₀ hB hk
  have hC₅ : 3*B^5 ≤ C := mul_le_mul_of_nonneg_left (hpower 5 (by norm_num)) (by norm_num)
  have hC₂ : B^2 ≤ C := (hpower 2 (by norm_num)).trans (by
    dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity])
  have hBC : B ≤ C := (le_self_pow₀ hB (by norm_num : 2 ≠ 0)).trans hC₂
  have hc : 0 ≤ cap := le_min zero_le_one (by dsimp only [X,Y]; positivity)
  have hc₁ : cap ≤ 1 := min_le_left _ _
  have hgU : |g| ≤ B*U^(-(2 : ℝ)) := by
    have hh := hCap.trans (mul_le_mul_of_nonneg_left hc₁ hB₀)
    rw [mul_one] at hh
    rw [Real.rpow_neg hU.le,Real.rpow_two,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < U^2)).mpr hh
  have hAEq : A^2 = U^(-(2 : ℝ)) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hU.le]
    congr 1
    norm_num
  have hgE : |ge| ≤ C*A^2 := by
    rw [hAEq]
    exact (hg.trans (mul_le_mul_of_nonneg_left hgU hB₀)).trans
      (by rw [← mul_assoc,← pow_two]; gcongr)
  have hdg : |ge-g| ≤ C*eps*l*A^2 := by
    rw [hAEq]
    refine hGamma.trans ((mul_le_mul_of_nonneg_left hgU (by dsimp only [l]; positivity)).trans ?_)
    calc
      _ = B^2*eps*l*U^(-(2 : ℝ)) := by ring
      _ ≤ _ := by dsimp only [l]; gcongr
  obtain ⟨hinv,hdi⟩ := retained_inverse_radius_squared hU hB he₀ hr hre
    ((le_abs_self r).trans hrMax) ((le_abs_self re).trans hreMax) hRadius
  have hi : |(re^2)⁻¹| ≤ C*A^2 := hinv.trans (by rw [hAEq]; gcongr)
  have hdi' : |(re^2)⁻¹-(r^2)⁻¹| ≤ C*eps*l*A^2 := by
    have hs : U^(a-1-loss) ≤ l*A^2 := by
      rw [hAEq]
      dsimp only [l]
      rw [← Real.rpow_add hU]
      exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    have hCoeff : 2*B^6 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ B^6 by positivity]
    calc
      _ ≤ (C*eps)*(l*A^2) := hdi.trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hCoeff he₀) hs (by positivity) (by positivity))
      _ = _ := by ring
  obtain ⟨hgr,hgre,hdgre⟩ := retained_capped_radius_lapse hU hU₁ hB ha he₀ hc
    hrMax hreMax hCap hRadius hGamma hg
  have hdu' : |rue-ru| ≤ C*eps*l :=
    hdu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hBC he₀)
      (Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)) (by positivity) (by positivity))
  have hC₅' : B^5 ≤ C := (hpower 5 (by norm_num)).trans
    (by dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity])
  exact d2sharp_scaled_forcing (h := h) hU hU₁ hW hW₁ hloss hout hτ hC₀ ⟨he₀,he₁⟩
    (hru.trans hBC) (hrue.trans hBC) (hp.trans (by dsimp only [A,Z]; gcongr))
    (hpe.trans (by dsimp only [A,Z]; gcongr)) (hN.trans (by dsimp only [A]; gcongr))
    hdu' (hdp.trans (by dsimp only [A,Z,l,m]; gcongr)) (hdN.trans (by dsimp only [l,A]; gcongr))
    hi hdi' hgE hdg (hgr.trans (mul_le_mul_of_nonneg_right hC₅' hc))
    (hgre.trans (mul_le_mul_of_nonneg_right hC₅' hc))
    (hdgre.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₅
        (show 0 ≤ eps*l*cap by dsimp only [l]; positivity)))

end CriticalCollapse.Cond.FirstStripD2
