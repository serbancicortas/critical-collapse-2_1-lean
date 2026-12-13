module

public import CriticalCollapse.Proofs.B03265.CornerRectSecondTransport
public import CriticalCollapse.Proofs.B03265.CornerRectKernels

@[expose] public section
namespace CriticalCollapse.B03265
open Set MeasureTheory AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, literal order-two row normalization
: divide the actual
weighted identity by its positive final radius power. -/
theorem bnc0903_rect_normalize_row {c x y q ell : ℝ}
    {r T H L : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (v : Bool) (hr : 0 < r p)
    (htransport : (r p)^(q/2)*T p =
      (r (characteristicPoint c v p 0))^(q/2)*T (characteristicPoint c v p 0)+
      ∫ t in (0:ℝ)..characteristicLength c v p,
        (r (characteristicPoint c v p t))^(q/2-1)*
          (ell*rectCrossSlope c x y r v (characteristicPoint c v p t)*
            H (characteristicPoint c v p t)+L (characteristicPoint c v p t))/2) :
    T p=edgeWeight c r v q p*T (characteristicPoint c v p 0)+
      ∫ t in (0:ℝ)..characteristicLength c v p,
        rectSecondKernel c x y r v q ell p t*H (characteristicPoint c v p t)+
          rectSecondWeight c r v q p t*L (characteristicPoint c v p t) := by
  have hden : (r p)^(q/2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  calc
    T p = ((r (characteristicPoint c v p 0))^(q/2)*T (characteristicPoint c v p 0)+
      ∫ t in (0:ℝ)..characteristicLength c v p,
        (r (characteristicPoint c v p t))^(q/2-1)*
          (ell*rectCrossSlope c x y r v (characteristicPoint c v p t)*
            H (characteristicPoint c v p t)+L (characteristicPoint c v p t))/2)/(r p)^(q/2) :=
      (eq_div_iff hden).2 (by linarith)
    _ = _ := by
      rw [add_div,← intervalIntegral.integral_div]
      congr 1
      · unfold edgeWeight
        ring
      · apply intervalIntegral.integral_congr
        intro t ht
        unfold rectSecondKernel rectSecondWeight
        ring

/-- Graph node BNC09-03, actual rectangular normalized AXC2b rows
: the actual mixed, outgoing-pure, and
incoming-pure second derivatives obey the two coupled integral rows
and the triangular P1 row on their exact closed source rectangle. -/
theorem bnc0903_actual_rectangle_second_rows {Λ c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y \ {(c,c)}) :
    let D := cornerNullRectangle c x y
    let T := partialU D (partialV D φ)
    let Q1 := partialV D (partialV D φ)
    let P1 := partialU D (partialU D φ)
    (T p=edgeWeight c r true 3 p*T (p.1,c)+
      ∫ t in (0:ℝ)..p.2-c,
        rectSecondKernel c x y r true 3 1 p t*Q1 (p.1,c+t)+
          rectSecondWeight c r true 3 p t*axc2bL2 D r φ (p.1,c+t)) ∧
    (Q1 p=edgeWeight c r false 1 p*Q1 (c,p.2)+
      ∫ t in (0:ℝ)..c-p.1,
        rectSecondKernel c x y r false 1 3 p t*T (c-t,p.2)-
          rectSecondWeight c r false 1 p t*axc2bL2 D r φ (c-t,p.2)) ∧
    (P1 p=edgeWeight c r true 1 p*P1 (p.1,c)+
      ∫ t in (0:ℝ)..p.2-c,
        rectSecondKernel c x y r true 1 3 p t*T (p.1,c+t)+
          rectSecondWeight c r true 1 p t*axc2bL1 D r φ (p.1,c+t)) := by
  let D := cornerNullRectangle c x y
  let U := partialU D
  let V := partialV D
  let T := U (V φ)
  let Q1 := V (V φ)
  let P1 := U (U φ)
  have hr1 : ContDiffOn ℝ 1 r D := hX.2.2.2.1.of_le (by norm_num)
  have hrp := (bnc0903_rectangle_radius_positive hx hy hr1 R hR p hp.1).2 hp.2
  have rows := bnc0903_actual_rectangle_second_integrals hx hy hX R hR hp
  have rowM := bnc0903_rect_normalize_row (T := T) (H := Q1) (L := axc2bL2 D r φ)
    (q := 3) (ell := 1) true hrp (by
      simp only [rectCrossSlope,ite_true,one_mul,show (3/2:ℝ)-1=1/2 by norm_num]
      change (r p)^(3/2:ℝ)*T p = (r (characteristicPoint c true p 0))^(3/2:ℝ)*
        T (characteristicPoint c true p 0)+
        ∫ t in (0:ℝ)..characteristicLength c true p,
          (fun z => (r z)^(1/2:ℝ)*(-U r z*Q1 z+axc2bL2 D r φ z)/2)
            (characteristicPoint c true p t)
      rw [bnc0904_characteristicIntegral_reparam c true p
        (fun z => (r z)^(1/2:ℝ)*(-U r z*Q1 z+axc2bL2 D r φ z)/2)]
      simpa only [characteristicPoint,ite_true,add_zero] using rows.1)
  have rowQ := bnc0903_rect_normalize_row (T := Q1) (H := T) (L := fun z => -axc2bL2 D r φ z)
    (q := 1) (ell := 3) false hrp (by
      simp only [rectCrossSlope,Bool.false_eq_true,ite_false,show (1/2:ℝ)-1= -(1/2) by norm_num]
      change (r p)^(1/2:ℝ)*Q1 p = (r (characteristicPoint c false p 0))^(1/2:ℝ)*
        Q1 (characteristicPoint c false p 0)+
        ∫ t in (0:ℝ)..characteristicLength c false p,
          (fun z => (r z)^(-(1/2):ℝ)*(3*V r z*T z-axc2bL2 D r φ z)/2)
            (characteristicPoint c false p t)
      rw [bnc0904_characteristicIntegral_reparam c false p
        (fun z => (r z)^(-(1/2):ℝ)*(3*V r z*T z-axc2bL2 D r φ z)/2)]
      simpa only [characteristicPoint,Bool.false_eq_true,ite_false,sub_zero,sub_eq_add_neg,neg_zero,add_zero] using rows.2.1)
  have rowP := bnc0903_rect_normalize_row (T := P1) (H := T) (L := axc2bL1 D r φ)
    (q := 1) (ell := 3) true hrp (by
      simp only [rectCrossSlope,ite_true,show (1/2:ℝ)-1= -(1/2) by norm_num]
      change (r p)^(1/2:ℝ)*P1 p = (r (characteristicPoint c true p 0))^(1/2:ℝ)*
        P1 (characteristicPoint c true p 0)+
        ∫ t in (0:ℝ)..characteristicLength c true p,
          (fun z => (r z)^(-(1/2):ℝ)*(3*(-U r z)*T z+axc2bL1 D r φ z)/2)
            (characteristicPoint c true p t)
      rw [bnc0904_characteristicIntegral_reparam c true p
        (fun z => (r z)^(-(1/2):ℝ)*(3*(-U r z)*T z+axc2bL1 D r φ z)/2)]
      simpa only [characteristicPoint,ite_true,add_zero,mul_neg,neg_mul] using rows.2.2)
  exact ⟨by simpa only [characteristicPoint,characteristicLength,ite_true,add_zero] using rowM,
    by simpa only [characteristicPoint,characteristicLength,Bool.false_eq_true,ite_false,sub_zero,
      mul_neg,sub_eq_add_neg,neg_zero,add_zero] using rowQ,
    by simpa only [characteristicPoint,characteristicLength,ite_true,add_zero] using rowP⟩

end CriticalCollapse.B03265
