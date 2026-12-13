module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.StripFamilyVariation
public import CriticalCollapse.Proofs.BdSmall2.BdSmall

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam B0 Elem

/-- On the part of the incoming interval where the absolute endpoint sizes
do not absorb epsilon, the physical seam width absorbs any prescribed
polynomial loss. Both the cutoff and its exponent are independent of the fields. -/
theorem regionIIEpsilonPart2_hardWidthCutoff {n : ℕ} (hn : 1 ≤ n) {η m : ℝ}
    (hη : 0 < η) (hm : 0 < m) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e, ∀ v ∈ Icc (uEps ε) 0,
      ∀ x > (0:ℝ), ε ≤ x^η → |b0Vchart n v| ≤ ε*x^m := by
  let p : ℝ := 1/(2*(n:ℝ))
  let d := 1+m/η
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨e,he,_,small⟩ := BdSmall2.bdSmall (div_pos (chartExp_pos hn) hd) (le_refl (1:ℝ))
  refine ⟨e,he,?_⟩
  intro ε hε v hv x hx hbranch
  have hcut := small ε hε.1 hε.2.le
  rw [one_mul] at hcut
  have hp : |v|^p ≤ |uEps ε|^p := Real.rpow_le_rpow (abs_nonneg _)
    (abs_le_abs_of_nonpos hv.2 hv.1) (chartExp_pos hn).le
  change |- |v|^p| ≤ _
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ |uEps ε|^p := hp
    _ = (|uEps ε|^(p/d))^d := by rw [← Real.rpow_mul (abs_nonneg _),div_mul_cancel₀ _ hd.ne']
    _ ≤ ε^d := Real.rpow_le_rpow (by positivity) hcut hd.le
    _ = ε*ε^(m/η) := by rw [show d = 1+m/η by rfl,Real.rpow_add hε.1,Real.rpow_one]
    _ ≤ ε*(x^η)^(m/η) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hε.1.le hbranch (div_pos hm hη).le) hε.1.le
    _ = _ := by rw [← Real.rpow_mul hx.le,show η*(m/η) = m by field_simp]

/-- Variation of a paired difference along two closed outgoing segments.
Each segment may use its own coordinate and domain. -/
theorem regionIIEpsilonPart2_pairedVariation {D E : Set (ℝ × ℝ)}
    {Ob rb fb Oe re fe : ℝ × ℝ → ℝ} {Λ S u a b w z ε : ℝ}
    (hb : IsDoubleNullSolution 3 Λ D Ob rb fb) (he : IsDoubleNullSolution 3 Λ E Oe re fe)
    (hvb : ∀ p ∈ D, 0 < partialV D rb p) (hve : ∀ p ∈ E, 0 < partialV E re p)
    (hdb : ∀ y ∈ Icc a b, (u,y) ∈ D) (hde : ∀ y ∈ Icc w z, (u,y) ∈ E)
    (hab : a ≤ b) (hwz : w ≤ z) (hε : ε ∈ Icc (0:ℝ) 1) (q : KFamily)
    (hslB : ∀ y ∈ Icc a b, |partialV D (q.value D Ob rb fb) (u,y)| ≤ S)
    (hslE : ∀ y ∈ Icc w z, |partialV E (q.value E Oe re fe) (u,y)| ≤ S) :
    let diff := fun v W => q.value E Oe re fe (u,W)-q.scale ε*q.value D Ob rb fb (u,v)
    |diff b z-diff a w| ≤ ((b-a)+(z-w))*S := by
  intro diff
  have variation {F : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ} {l h : ℝ}
      (sol : IsDoubleNullSolution 3 Λ F O r f) (rv : ∀ p ∈ F, 0 < partialV F r p)
      (hlh : l ≤ h) (dom : ∀ y ∈ Icc l h, (u,y) ∈ F)
      (slope : ∀ y ∈ Icc l h, |partialV F (q.value F O r f) (u,y)| ≤ S) :
      |q.value F O r f (u,h)-q.value F O r f (u,l)| ≤ (h-l)*S := by
    have H := Source.chart_slice_REG hlh sol.2.1 dom (Source.kFamily_regular sol rv q)
    exact (variation_le_integral hlh H.1 H.2.1 H.2.2).trans (integral_abs_le_length hlh H.2.2 slope)
  let B := q.value D Ob rb fb
  let P := q.value E Oe re fe
  have hscaled : |q.scale ε*(B (u,b)-B (u,a))| ≤ (b-a)*S := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_abs_le_one q hε.1 hε.2)).trans
      (variation hb hvb hab hdb hslB)
  calc
    _ = |(P (u,z)-P (u,w))-q.scale ε*(B (u,b)-B (u,a))| := by
      dsimp only [diff,P,B]; congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add (variation he hve hwz hde hslE) hscaled).trans_eq (by ring))

/-- For fixed incoming time, one native seam bound on the complementary
branch suffices for the zero-edge bound and the full frozen strip bound.
The outgoing arguments can be chosen independently in their closed intervals. -/
theorem regionIIEpsilonPart2_familyReduction {D E : Set (ℝ × ℝ)}
    {Ob rb fb Oe re fe : ℝ × ℝ → ℝ} {Λ S C u V W ε η : ℝ}
    (hb : IsDoubleNullSolution 3 Λ D Ob rb fb) (he : IsDoubleNullSolution 3 Λ E Oe re fe)
    (hvb : ∀ p ∈ D, 0 < partialV D rb p) (hve : ∀ p ∈ E, 0 < partialV E re p)
    (hdb : ∀ y ∈ Icc V 0, (u,y) ∈ D) (hde : ∀ y ∈ Icc W 0, (u,y) ∈ E)
    (hV : V ≤ 0) (hW : W ≤ 0) (hWV : |W| ≤ |V|) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hx : 0 < |u|) (hx1 : |u| ≤ 1) (hη : 0 ≤ η) (hε : ε ∈ Icc (0:ℝ) 1)
    (hwidth : |V| ≤ ε*|W|^(1/2:ℝ)) (hpoly : ε ≤ |u|^η → |V| ≤ ε*|u|^(19:ℝ))
    (q : KFamily)
    (hslB : ∀ y ∈ Icc V 0, |partialV D (q.value D Ob rb fb) (u,y)| ≤ S*|u|^(-20:ℝ))
    (hslE : ∀ y ∈ Icc W 0, |partialV E (q.value E Oe re fe) (u,y)| ≤ S*|u|^(-20:ℝ)) :
    let diff := fun v w => q.value E Oe re fe (u,w)-q.scale ε*q.value D Ob rb fb (u,v)
    (|u|^η ≤ ε → |diff 0 0| ≤ C*ε*|u|^(-q.weight-η)) →
    (∀ v ∈ Icc V 0, ∀ w ∈ Icc W 0, |diff v w-diff 0 0| ≤
      2*S*(ε*|W|^(1/2:ℝ)*|u|^(-20:ℝ))) ∧
    (∀ A ≥ (0:ℝ), (ε < |u|^η → |diff V W| ≤
        A*(ε*|u|^(-q.weight-η)+ε*|V| *|u|^(-10:ℝ))) →
      |diff 0 0| ≤ (C+2*A+2*S)*ε*|u|^(-q.weight-η) ∧
      ∀ v ∈ Icc V 0, ∀ w ∈ Icc W 0, |diff v w| ≤
        (C+2*A+2*S)*(ε*|u|^(-q.weight-η)+ε*|W|^(1/2:ℝ)*|u|^(-20:ℝ))) := by
  intro diff endpoint
  have raw (v : ℝ) (hv : v ∈ Icc V 0) (w : ℝ) (hw : w ∈ Icc W 0) :
      |diff v w-diff 0 0| ≤ 2*S*(|V| *|u|^(-20:ℝ)) := by
    have subB := Icc_subset_Icc_left (b := 0) hv.1
    have subE := Icc_subset_Icc_left (b := 0) hw.1
    have H := regionIIEpsilonPart2_pairedVariation hb he hvb hve
      (fun y hy => hdb y (subB hy)) (fun y hy => hde y (subE hy)) hv.2 hw.2 hε q
      (fun y hy => hslB y (subB hy)) (fun y hy => hslE y (subE hy))
    have hlen : (0-v)+(0-w) ≤ 2*|V| := by
      have vlen := abs_le_abs_of_nonpos hv.2 hv.1
      have wlen := (abs_le_abs_of_nonpos hw.2 hw.1).trans hWV
      rw [abs_of_nonpos hv.2] at vlen; rw [abs_of_nonpos hw.2] at wlen
      linarith
    rw [abs_sub_comm]
    exact H.trans ((mul_le_mul_of_nonneg_right hlen (mul_nonneg hS (Real.rpow_nonneg hx.le _))).trans_eq (by ring))
  have osc (v : ℝ) (hv : v ∈ Icc V 0) (w : ℝ) (hw : w ∈ Icc W 0) :=
    (raw v hv w hw).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hwidth (Real.rpow_nonneg hx.le (-20:ℝ))) (by positivity : 0 ≤ 2*S))
  refine ⟨osc,?_⟩
  intro A hA seam
  have hlead := Real.rpow_pos_of_pos hx (-q.weight-η)
  have hcoef : 0 ≤ C+2*A+2*S := by positivity
  have edge : |diff 0 0| ≤ (C+2*A+2*S)*ε*|u|^(-q.weight-η) := by
    rcases le_or_gt (|u|^η) ε with small | hard
    · exact (endpoint small).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hA,hS]) hε.1) hlead.le)
    have hthin := hpoly hard.le
    have hweight {a : ℝ} (ha : -q.weight-η ≤ 19+a) :
        |V| *|u|^a ≤ ε*|u|^(-q.weight-η) := by
      calc
        _ ≤ (ε*|u|^(19:ℝ))*|u|^a := mul_le_mul_of_nonneg_right hthin (Real.rpow_nonneg hx.le _)
        _ = ε*|u|^(19+a) := by rw [mul_assoc,← Real.rpow_add hx]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 ha) hε.1
    have H := hweight (a := -20) (by linarith only [(weight_bounds q).1,hη])
    have H' := hweight (a := -10) (by linarith only [(weight_bounds q).1,hη])
    have rem : ε*|V| *|u|^(-10:ℝ) ≤ ε*|u|^(-q.weight-η) := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hε.2).trans H'
    have move := (raw V ⟨le_rfl,hV⟩ W ⟨le_rfl,hW⟩).trans (mul_le_mul_of_nonneg_left H (by positivity))
    have err := (seam hard).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) rem) hA)
    calc
      _ ≤ |diff V W-diff 0 0|+|diff V W| := by
        simpa only [abs_sub_comm (diff 0 0),sub_zero] using abs_sub_le (diff 0 0) (diff V W) 0
      _ ≤ _ := (add_le_add move err).trans (by nlinarith only [mul_nonneg hC (mul_nonneg hε.1 hlead.le)])
  refine ⟨edge,?_⟩
  intro v hv w hw
  calc
    _ ≤ |diff v w-diff 0 0|+|diff 0 0| := by simpa only [sub_zero] using abs_sub_le (diff v w) (diff 0 0) 0
    _ ≤ _ := (add_le_add (osc v hv w hw) edge).trans (by
      rw [mul_add]
      have nonneg : 0 ≤ ε*|W|^(1/2:ℝ)*|u|^(-20:ℝ) := mul_nonneg
        (mul_nonneg hε.1 (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg hx.le _)
      nlinarith only [mul_nonneg (show 0 ≤ C+2*A by positivity) nonneg])

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_hardWidthCutoff
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_pairedVariation

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_familyReduction
