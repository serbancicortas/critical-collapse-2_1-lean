module

public import CriticalCollapse.Proofs.B03265.CornerRectKernels
public import CriticalCollapse.Proofs.B03265.CornerOrderTwo
public import CriticalCollapse.Proofs.Bnc04d.Forcing

@[expose] public section
namespace CriticalCollapse.B03265
open Set MeasureTheory Real AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, endpoint-insensitive integral estimate
: an integrable majorant on the open characteristic
controls the actual integral, including either singular endpoint. -/
theorem bnc0903_integral_abs_le_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hb : ∀ t ∈ Ioo a b, |f t| ≤ g t) :
    |∫ t in a..b, f t| ≤ ∫ t in a..b, g t := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le (f := f) hab
    (by
      filter_upwards [volume.ae_ne b] with t ht hmem
      simpa only [Real.norm_eq_abs] using hb t ⟨hmem.1,lt_of_le_of_ne hmem.2 ht⟩) hg
  simpa only [Real.norm_eq_abs] using hh

/-- Graph node BNC09-03, rectangular edge forcing: every positive-power actual edge weight is at most one. -/
theorem bnc0903_rect_edgeWeight_bound {c x y q : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) (hne : p ≠ (c,c))
    (v : Bool) (hq : 0 < q) : |edgeWeight c r v q p| ≤ 1 := by
  have hh := bnc0903_rectangle_radius_bounds hx hy hr R hR p hp
  have hp0 := (bnc0903_rectangle_radius_positive hx hy hr R hR p hp).2 hne
  have hedge : 0 ≤ r (characteristicPoint c v p 0) ∧
      r (characteristicPoint c v p 0) ≤ r p := by
    cases v
    · simpa only [characteristicPoint,Bool.false_eq_true,ite_false,sub_zero] using hh.2.2.2.2
    · simpa only [characteristicPoint,ite_true,add_zero] using hh.2.2.2.1
  unfold edgeWeight
  rw [abs_of_nonneg (div_nonneg (rpow_nonneg hedge.1 _) (rpow_pos_of_pos hp0 _).le),
    div_le_one (rpow_pos_of_pos hp0 _)]
  exact rpow_le_rpow hedge.1 hedge.2 (by linarith)

/-- Graph node BNC09-03, actual half-power row bound: Q1 and P1 have the full flat mass profile plus uniformly bounded
edge/source forcing on an arbitrary source rectangle. -/
theorem bnc0903_rect_half_row_bound {c x y B L S Yedge : ℝ}
    (hx : 0 < x) (hy : 0 < y) {r Y H F : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) (hne : p ≠ (c,c))
    (v : Bool) (_hB : 0 ≤ B) (hL : 0 ≤ L) (_hS : 0 ≤ S) (he : |Yedge| ≤ B)
    (hH : ∀ t ∈ Ioo 0 (characteristicLength c v p), |H (characteristicPoint c v p t)| ≤ S)
    (hF : ∀ t ∈ Ioo 0 (characteristicLength c v p), |F (characteristicPoint c v p t)| ≤ L)
    (hrow : Y p=edgeWeight c r v 1 p*Yedge+
      ∫ t in (0:ℝ)..characteristicLength c v p,
        rectSecondKernel c x y r v 1 3 p t*H (characteristicPoint c v p t)+
          rectSecondWeight c r v 1 p t*F (characteristicPoint c v p t)) :
    |Y p| ≤ B+4*L+(11/10:ℝ)*
      flatMass (if v then c-p.1 else p.2-c) (characteristicLength c v p) 1 3*S := by
  let b := if v then c-p.1 else p.2-c
  let l := characteristicLength c v p
  have hb : 0 ≤ b := by cases v <;> dsimp [b] <;> linarith [hp.1.2,hp.2.1]
  have hl : 0 ≤ l := by cases v <;> dsimp [l,characteristicLength] <;> linarith [hp.1.2,hp.2.1]
  have hgap : 0 < b+l := by
    have heq : b+l=p.2-p.1 := by cases v <;> dsimp [b,l,characteristicLength] <;> ring
    rw [heq]
    by_contra hn
    have heq : p.1=c ∧ p.2=c := by constructor <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext heq.1 heq.2)
  obtain ⟨hi,hmass⟩ := bnc0904_flatKernel_mass (lambda := 1) hb hl hgap (show (0:ℝ)<1 by norm_num)
  have hmass0 := (bnc0904_flatMass_bounds hb hl hgap (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤1 by norm_num)).1
  have hmass1 : flatMass b l 1 1 ≤ 1 := by
    simpa only [div_one] using (bnc0904_flatMass_bounds hb hl hgap (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤1 by norm_num)).2
  have hInt := bnc0903_integral_abs_le_Ioo hl (hi.const_mul ((33/10:ℝ)*S+4*L)) (f := fun t =>
    rectSecondKernel c x y r v 1 3 p t*H (characteristicPoint c v p t)+
      rectSecondWeight c r v 1 p t*F (characteristicPoint c v p t)) (by
        intro t ht
        obtain ⟨hw,hk,hsource⟩ := bnc0903_rect_half_kernel_bound hx hy hr R hR hp hne v ht
        have hflat0 : 0 ≤ flatKernel b l 1 1 t := by
          unfold flatKernel
          exact div_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (by linarith [ht.1]) _))
            (rpow_nonneg (by linarith) _)
        have hcoef : 0 ≤ rectCrossSlope c x y r v (characteristicPoint c v p t) := by
          have hm := bnc0903_rect_characteristic_mem hp v (Ioo_subset_Icc_self ht)
          have hs := bnc0903_rectangle_radius_bounds hx hy hr R hR _ hm
          cases v <;> dsimp [rectCrossSlope] <;> linarith [hs.1.1,hs.2.1.1]
        have hk0 : 0 ≤ rectSecondKernel c x y r v 1 3 p t := by
          unfold rectSecondKernel
          positivity
        have hk3 : rectSecondKernel c x y r v 1 3 p t ≤ (33/10:ℝ)*flatKernel b l 1 1 t := by
          have hh := mul_le_mul_of_nonneg_left hk (show (0:ℝ)≤3 by norm_num)
          convert hh using 1 <;> dsimp [rectSecondKernel,b,l] <;> ring
        calc
          _ ≤ |rectSecondKernel c x y r v 1 3 p t| *|H (characteristicPoint c v p t)|+
              |rectSecondWeight c r v 1 p t| *|F (characteristicPoint c v p t)| := by
            simpa only [abs_mul] using abs_add_le
              (rectSecondKernel c x y r v 1 3 p t*H (characteristicPoint c v p t))
              (rectSecondWeight c r v 1 p t*F (characteristicPoint c v p t))
          _ ≤ ((33/10:ℝ)*flatKernel b l 1 1 t)*S+(4*flatKernel b l 1 1 t)*L := by
            rw [abs_of_nonneg hk0,abs_of_nonneg hw]
            exact add_le_add (mul_le_mul hk3 (hH t ht) (abs_nonneg _) (by positivity))
              (mul_le_mul hsource (hF t ht) (abs_nonneg _) (by positivity))
          _ = _ := by ring)
  rw [intervalIntegral.integral_const_mul,hmass] at hInt
  have hprofile : flatMass b l 1 3=3*flatMass b l 1 1 := by unfold flatMass; ring
  rw [hrow]
  have hEdge : |edgeWeight c r v 1 p*Yedge| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul (bnc0903_rect_edgeWeight_bound hx hy hr R hR hp hne v (by norm_num)) he
      (abs_nonneg _) (by norm_num)).trans (by simp)
  have hh := (abs_add_le _ _).trans (add_le_add hEdge hInt)
  change _ ≤ B+4*L+(11/10:ℝ)*flatMass b l 1 3*S
  rw [hprofile]
  nlinarith [mul_le_mul_of_nonneg_left hmass1 (show 0 ≤ 4*L by positivity)]

/-- Graph node BNC09-03, rectangular M-row absorption: substitution of the full Q1 mass profile into the actual M
row has factor at most one half, uniformly in rectangle aspect ratio. -/
theorem bnc0903_rect_M_row_bound {c x y B L D S Yedge : ℝ}
    (hx : 0 < x) (hy : 0 < y) {r Y H F : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) (hne : p ≠ (c,c))
    (_hB : 0 ≤ B) (hL : 0 ≤ L) (hD : 0 ≤ D) (hS : 0 ≤ S) (he : |Yedge| ≤ B)
    (hH : ∀ t ∈ Ioo 0 (p.2-c), |H (p.1,c+t)| ≤
      D+(11/10:ℝ)*flatMass t (c-p.1) 1 3*S)
    (hF : ∀ t ∈ Ioo 0 (p.2-c), |F (p.1,c+t)| ≤ L)
    (hrow : Y p=edgeWeight c r true 3 p*Yedge+
      ∫ t in (0:ℝ)..p.2-c,
        rectSecondKernel c x y r true 3 1 p t*H (p.1,c+t)+
          rectSecondWeight c r true 3 p t*F (p.1,c+t)) :
    |Y p| ≤ B+D+4*L+(1/2:ℝ)*S := by
  let b := c-p.1
  let l := p.2-c
  have hb : 0 ≤ b := by dsimp [b]; linarith [hp.1.2]
  have hl : 0 ≤ l := by dsimp [l]; linarith [hp.2.1]
  have hgap : 0 < b+l := by
    by_contra hn
    have heq : p.1=c ∧ p.2=c := by constructor <;> dsimp [b,l] at hn <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext heq.1 heq.2)
  obtain ⟨hi,hmass⟩ := bnc0904_flatKernel_mass (lambda := 1) hb hl hgap (show (0:ℝ)<3 by norm_num)
  have hic := bnc0904_flat_composition_integrable (q := 3) (lambda := 1) (qi := 1) (lambdai := 3)
    hb hl hgap (by norm_num) (by norm_num) (by norm_num)
  have hmajor := (hi.const_mul ((11/10:ℝ)^2*D+8*L)).add (hic.const_mul ((11/10:ℝ)^3*S))
  have hInt := bnc0903_integral_abs_le_Ioo hl hmajor (f := fun t =>
    rectSecondKernel c x y r true 3 1 p t*H (p.1,c+t)+
      rectSecondWeight c r true 3 p t*F (p.1,c+t)) (by
        intro t ht
        obtain ⟨hk0,hk,hw0,hw⟩ := bnc0903_rect_M_kernel_bound hx hy hr R hR hp hne ht
        have hf0 : 0 ≤ flatKernel b l 3 1 t := by
          unfold flatKernel
          exact div_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (by linarith [ht.1]) _))
            (rpow_nonneg (by linarith) _)
        have hprofile0 : 0 ≤ flatMass t b 1 3 :=
          (bnc0904_flatMass_bounds ht.1.le hb (by linarith [ht.1]) (by norm_num) (by norm_num)).1
        calc
          _ ≤ |rectSecondKernel c x y r true 3 1 p t| *|H (p.1,c+t)|+
              |rectSecondWeight c r true 3 p t| *|F (p.1,c+t)| := by
            simpa only [abs_mul] using abs_add_le
              (rectSecondKernel c x y r true 3 1 p t*H (p.1,c+t))
              (rectSecondWeight c r true 3 p t*F (p.1,c+t))
          _ ≤ ((11/10:ℝ)^2*flatKernel b l 3 1 t)*(D+(11/10:ℝ)*flatMass t b 1 3*S)+
              (8*flatKernel b l 3 1 t)*L := by
            rw [abs_of_nonneg hk0,abs_of_nonneg hw0]
            exact add_le_add (mul_le_mul hk (hH t ht) (abs_nonneg _) (by positivity))
              (mul_le_mul hw (hF t ht) (abs_nonneg _) (by positivity))
          _ = _ := by ring)
  rw [intervalIntegral.integral_add (hi.const_mul _) (hic.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hmass] at hInt
  have hmass1 : flatMass b l 3 1 ≤ (1/3:ℝ) :=
    (bnc0904_flatMass_bounds hb hl hgap (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num)).2
  have hloop := gtCtAxc2b_flatMass_le hb hl hgap
  have hκ : Ready141.gtCtAxc2bFlatFactor*(11/10:ℝ)^3 ≤ 1/2 := by
    nlinarith [bnc0903_flat_orderTwo_lt_third.le]
  have hforcing : ((11/10:ℝ)^2*D+8*L)*flatMass b l 3 1 ≤ D+4*L := by
    have hh := mul_le_mul_of_nonneg_left hmass1
      (by positivity : 0 ≤ (11/10:ℝ)^2*D+8*L)
    nlinarith
  have hloop' : ((11/10:ℝ)^3*S)*axc2bFlatTwoStepMass b l ≤ (1/2:ℝ)*S := by
    have hh := mul_le_mul_of_nonneg_left hloop (by positivity : 0 ≤ (11/10:ℝ)^3*S)
    have hh' := mul_le_mul_of_nonneg_right hκ hS
    nlinarith
  change |∫ t in (0:ℝ)..l,
    rectSecondKernel c x y r true 3 1 p t*H (p.1,c+t)+
      rectSecondWeight c r true 3 p t*F (p.1,c+t)| ≤
    ((11/10:ℝ)^2*D+8*L)*flatMass b l 3 1+
      ((11/10:ℝ)^3*S)*axc2bFlatTwoStepMass b l at hInt
  have hEdge : |edgeWeight c r true 3 p*Yedge| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul (bnc0903_rect_edgeWeight_bound hx hy hr R hR hp hne true (by norm_num)) he
      (abs_nonneg _) (by norm_num)).trans (by simp)
  rw [hrow]
  have hh := (abs_add_le _ _).trans (add_le_add hEdge hInt)
  linarith

end CriticalCollapse.B03265
