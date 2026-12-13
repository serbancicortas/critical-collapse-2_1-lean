module

public import CriticalCollapse.Proofs.B03265.CornerRectRadius
public import CriticalCollapse.Proofs.Defs146.Axc2bKernels

@[expose] public section
namespace CriticalCollapse.B03265
open Set Real MeasureTheory AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- The actual cross slope on a source rectangle,;
. -/
noncomputable def rectCrossSlope (c x y : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (p : ℝ × ℝ) : ℝ :=
  if vertical then -partialU (cornerNullRectangle c x y) r p
  else partialV (cornerNullRectangle c x y) r p

/-- The normalized source kernel r(path)^(q/2-1)/(2r(p)^(q/2))
on the actual rectangle,. -/
noncomputable def rectSecondWeight (c : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (r (characteristicPoint c vertical p t))^(q/2-1)/(2*(r p)^(q/2))

/-- The actual homogeneous second-order transport kernel on a rectangle,
: (q,lambda)=(3,1),(1,3),(1,3). -/
noncomputable def rectSecondKernel (c x y : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q lambda : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  lambda*rectCrossSlope c x y r vertical (characteristicPoint c vertical p t)*
    rectSecondWeight c r vertical q p t

/-- Graph node BNC09-03, characteristic locality:
all source characteristic segments remain in the actual rectangle. -/
theorem bnc0903_rect_characteristic_mem {c x y : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cornerNullRectangle c x y) (v : Bool) {t : ℝ}
    (ht : t ∈ Icc 0 (characteristicLength c v p)) :
    characteristicPoint c v p t ∈ cornerNullRectangle c x y := by
  cases v <;> dsimp [characteristicPoint,characteristicLength] at ht ⊢
  · exact ⟨⟨by linarith [hp.1.1,ht.2],by linarith [ht.1]⟩,hp.2⟩
  · exact ⟨hp.1,⟨by linarith [ht.1],by linarith [hp.2.2,ht.2]⟩⟩

/-- Graph node BNC09-03, positive characteristic gaps: every open characteristic point avoids the corner. -/
theorem bnc0903_rect_characteristic_gap {c x y : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cornerNullRectangle c x y) (v : Bool) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength c v p)) :
    0 < (characteristicPoint c v p t).2-(characteristicPoint c v p t).1 := by
  cases v <;> dsimp [characteristicPoint] <;> linarith [hp.1.2,hp.2.1,ht.1]

/-- Graph node BNC09-03, rectangular M-row comparison: the genuine M kernel is bounded by 1.1² times its flat
kernel, and its lower-source kernel by eight times that flat kernel. -/
theorem bnc0903_rect_M_kernel_bound {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) (hne : p ≠ (c,c))
    {t : ℝ} (ht : t ∈ Ioo 0 (p.2-c)) :
    0 ≤ rectSecondKernel c x y r true 3 1 p t ∧
    rectSecondKernel c x y r true 3 1 p t ≤
      (11/10:ℝ)^2*flatKernel (c-p.1) (p.2-c) 3 1 t ∧
    0 ≤ rectSecondWeight c r true 3 p t ∧
    rectSecondWeight c r true 3 p t ≤ 8*flatKernel (c-p.1) (p.2-c) 3 1 t := by
  let z := characteristicPoint c true p t
  have hmem : z ∈ cornerNullRectangle c x y := bnc0903_rect_characteristic_mem hp true
    (show t ∈ Icc 0 (characteristicLength c true p) from ⟨ht.1.le,ht.2.le⟩)
  have hB := bnc0903_rectangle_radius_bounds hx hy hr R hR p hp
  have hI := bnc0903_rectangle_radius_bounds hx hy hr R hR z hmem
  have hp0 : 0 < r p := (bnc0903_rectangle_radius_positive hx hy hr R hR p hp).2 hne
  have hgapE : 0 < p.2-p.1 := by
    by_contra hn
    have he : p.1=c ∧ p.2=c := by constructor <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext he.1 he.2)
  have hgapI : 0 < z.2-z.1 := bnc0903_rect_characteristic_gap hp true ht
  have hcoef : 0 ≤ -partialU (cornerNullRectangle c x y) r z := by linarith [hI.1.1]
  have hcomp := gtCtAxc2b_kernelM_compare
    (m := (973/2000:ℝ)) (M := (1027/2000:ℝ)) (by norm_num) (by norm_num)
    hcoef hI.1.2 hgapE hgapI.le hB.2.2.1.1
    ((mul_pos (by norm_num : (0:ℝ)<973/2000) hgapI).le.trans hI.2.2.1.1) hI.2.2.1.2
  have hcompS := gtCtAxc2b_kernelM_compare
    (m := (2/5:ℝ)) (M := (1:ℝ)) (A := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hgapE hgapI.le
    (show (2/5:ℝ)*(p.2-p.1) ≤ r p by nlinarith [hB.2.2.1.1])
    ((mul_pos (by norm_num : (0:ℝ)<973/2000) hgapI).le.trans hI.2.2.1.1)
    (show r z ≤ 1*(z.2-z.1) by nlinarith [hI.2.2.1.2])
  have hk : rectSecondKernel c x y r true 3 1 p t =
      -partialU (cornerNullRectangle c x y) r z*sqrt (r z)/(2*r p*sqrt (r p)) := by
    dsimp only [rectSecondKernel,rectCrossSlope,rectSecondWeight,ite_true,one_mul]
    rw [show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
      (bnc0904_half_powers hp0.le).2.1]
    dsimp only [z]
    simp only [ite_true]
    ring
  have hs : rectSecondWeight c r true 3 p t = sqrt (r z)/(2*r p*sqrt (r p)) := by
    dsimp only [rectSecondWeight]
    rw [show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
      (bnc0904_half_powers hp0.le).2.1]
    dsimp only [z]
    ring
  have hf : flatKernel (c-p.1) (p.2-c) 3 1 t =
      sqrt (z.2-z.1)/(2*(p.2-p.1)*sqrt (p.2-p.1)) := by
    dsimp only [flatKernel]
    rw [show (c-p.1)+(p.2-c)=p.2-p.1 by ring,
      show (c-p.1)+t=z.2-z.1 by dsimp [z,characteristicPoint]; ring,
      show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
      (bnc0904_half_powers hgapE.le).2.1]
    field_simp
  rw [hk,hs]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [hf]
    exact hcomp.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · rw [hf]
    simpa only [one_mul] using hcompS.trans
      (mul_le_mul_of_nonneg_right (by norm_num : ((1:ℝ)/(2/5))^2 ≤ 8) (by positivity))

/-- Graph node BNC09-03, rectangular half-power comparison: the Q1 and P1 kernels cost at most 1.1 times their flat
kernels, and their source weights at most four times the flat weight. -/
theorem bnc0903_rect_half_kernel_bound {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) (hne : p ≠ (c,c))
    (v : Bool) {t : ℝ} (ht : t ∈ Ioo 0 (characteristicLength c v p)) :
    0 ≤ rectSecondWeight c r v 1 p t ∧
    rectCrossSlope c x y r v (characteristicPoint c v p t)*rectSecondWeight c r v 1 p t ≤
      (11/10:ℝ)*flatKernel (if v then c-p.1 else p.2-c) (characteristicLength c v p) 1 1 t ∧
    rectSecondWeight c r v 1 p t ≤
      4*flatKernel (if v then c-p.1 else p.2-c) (characteristicLength c v p) 1 1 t := by
  let z := characteristicPoint c v p t
  have hmem : z ∈ cornerNullRectangle c x y :=
    bnc0903_rect_characteristic_mem hp v (Ioo_subset_Icc_self ht)
  have hB := bnc0903_rectangle_radius_bounds hx hy hr R hR p hp
  have hI := bnc0903_rectangle_radius_bounds hx hy hr R hR z hmem
  have hp0 : 0 < r p := (bnc0903_rectangle_radius_positive hx hy hr R hR p hp).2 hne
  have hgapE : 0 < p.2-p.1 := by
    by_contra hn
    have he : p.1=c ∧ p.2=c := by constructor <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext he.1 he.2)
  have hgapI : 0 < z.2-z.1 := bnc0903_rect_characteristic_gap hp v ht
  have hcoef : (973/2000:ℝ) ≤ rectCrossSlope c x y r v z ∧
      rectCrossSlope c x y r v z ≤ (1027/2000:ℝ) := by
    cases v
    · exact hI.2.1
    · exact hI.1
  have hcomp := bnc0904_kernel32_flat (m := (973/2000:ℝ)) (M := (1027/2000:ℝ))
    (by norm_num) (by linarith [hcoef.1]) hcoef.2 hgapE hgapI hB.2.2.1.1 hI.2.2.1.1
  have hcompS := bnc0904_kernel32_flat (m := (1/4:ℝ)) (M := (1:ℝ)) (A := 1)
    (by norm_num) (by norm_num) (by norm_num) hgapE hgapI
    (show (1/4:ℝ)*(p.2-p.1) ≤ r p by nlinarith [hB.2.2.1.1])
    (show (1/4:ℝ)*(z.2-z.1) ≤ r z by nlinarith [hI.2.2.1.1])
  have hs : rectSecondWeight c r v 1 p t = 1/(2*sqrt (r p)*sqrt (r z)) := by
    dsimp only [rectSecondWeight]
    rw [show (1/2:ℝ)-1= -(1/2) by norm_num,
      (bnc0904_half_powers (by nlinarith [hI.2.2.1.1] : 0 ≤ r z)).2.2,
      ← sqrt_eq_rpow]
    dsimp only [z]
    ring
  have hf : flatKernel (if v then c-p.1 else p.2-c) (characteristicLength c v p) 1 1 t =
      1/(2*sqrt (p.2-p.1)*sqrt (z.2-z.1)) := by
    have he : (if v then c-p.1 else p.2-c)+characteristicLength c v p=p.2-p.1 := by
      cases v <;> dsimp [characteristicLength] <;> ring
    have hi : (if v then c-p.1 else p.2-c)+t=z.2-z.1 := by
      cases v <;> dsimp [z,characteristicPoint] <;> ring
    dsimp only [flatKernel]
    rw [he,hi,show (1/2:ℝ)-1= -(1/2) by norm_num,
      (bnc0904_half_powers hgapI.le).2.2,← sqrt_eq_rpow]
    field_simp
  rw [hs,hf]
  refine ⟨by positivity,?_,?_⟩
  · have hh := hcomp.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (1027/2000:ℝ)/(973/2000) ≤ 11/10) (by positivity))
    convert hh using 1
    ring
  · simpa only [one_div_div,one_mul,div_one] using hcompS

end CriticalCollapse.B03265
