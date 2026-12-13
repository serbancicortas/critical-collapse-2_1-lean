module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundFamilySlopes
public import CriticalCollapse.Proofs.BdFam.SourceRegularity

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam BdBondi Gt36

/-- The frozen C³ rows give the outgoing derivative bound for all eight
families at a point of the renormalized strip. -/
theorem regionIIEpsilonPart2_familySlopeFromJets {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    {u w C : ℝ} (hx : 0 < |u|) (hx1 : |u| ≤ 1) (hw : |w| ≤ 1) (hC : 0 ≤ C)
    (hr : 0 < partialV D r (u,w)) (hr' : partialV D r (u,w) ≤ 2*C) :
    let p := (u,w)
    let A := fun a : ℝ => C*(|u|^a + |w|^(1/2:ℝ)*|u|^(-20:ℝ))
    |bondiDr1 D r (lapseGamma D O r) p| ≤ A (-3) →
    |bondiDr2 D r (lapseGamma D O r) p| ≤ A (-4) →
    |bondiDr3 D r (lapseGamma D O r) p| ≤ A (-5) →
    |bondiDr2 D r (lapseGammaBar D r) p| ≤ A (-2) →
    |bondiDr3 D r (lapseGammaBar D r) p| ≤ A (-3) →
    |bondiDr2 D r φ p| ≤ A (-2) →
    |bondiDr3 D r φ p| ≤ A (-3) →
    |bondiDr2 D r (partialU D φ) p| ≤ A (-3) →
    ∀ q : KFamily, |partialV D (q.value D O r φ) p| ≤ (4*C^2)*|u|^(-20:ℝ) := by
  intro p A g1 g2 g3 b2 b3 f2 f3 n2 q
  have bound {z a : ℝ} (ha : (-20:ℝ) ≤ a) (hz : |z| ≤ A a) :
      |z| ≤ 2*C*|u|^(-20:ℝ) := by
    have hw' := Real.rpow_le_one (abs_nonneg w) hw (by norm_num : 0 ≤ (1/2:ℝ))
    have hA := Real.rpow_le_rpow_of_exponent_ge hx hx1 ha
    have hB := mul_le_of_le_one_left (Real.rpow_nonneg hx.le (-20:ℝ)) hw'
    exact hz.trans ((mul_le_mul_of_nonneg_left (add_le_add hA hB) hC).trans_eq (by ring))
  have hjet : |radial D r (q.value D O r φ) p| ≤ 2*C*|u|^(-20:ℝ) := by
    cases q with
    | gamma i =>
      fin_cases i
      · exact bound (by norm_num) g1
      · exact bound (by norm_num) g2
      · exact bound (by norm_num) g3
    | gammabar i =>
      fin_cases i
      · exact bound (by norm_num) b2
      · exact bound (by norm_num) b3
    | scalar i =>
      fin_cases i
      · exact bound (by norm_num) f2
      · exact bound (by norm_num) f3
    | radialNull => exact bound (by norm_num) n2
  have H := mul_le_mul hjet hr' hr.le (by positivity)
  rw [radial,abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne'] at H
  exact H.trans_eq (by ring)

/-- The endpoint and the outgoing slopes bound the seam differences at the
full frozen power on the subregion satisfying both displayed inequalities.
The same argument applies throughout each of its outgoing intervals. -/
theorem regionIIEpsilonPart2_familiesFromEndpoint {D E : Set (ℝ × ℝ)}
    {Ob rb fb Oe re fe : ℝ × ℝ → ℝ} {Λ C S u V W ε η : ℝ}
    (hb : IsDoubleNullSolution 3 Λ D Ob rb fb) (he : IsDoubleNullSolution 3 Λ E Oe re fe)
    (hvb : ∀ p ∈ D, 0 < partialV D rb p) (hve : ∀ p ∈ E, 0 < partialV E re p)
    (hdb : ∀ z ∈ Icc V 0, (u,z) ∈ D) (hde : ∀ z ∈ Icc W 0, (u,z) ∈ E)
    (hv : V ≤ 0) (hw : W ≤ 0) (hWV : |W| ≤ |V|) (hs : 0 ≤ S)
    (heps : ε ∈ Icc (0:ℝ) 1) (hx : 0 < |u|) (hx1 : |u| ≤ 1) (hη : 0 ≤ η)
    (hnarrow : |V| ≤ ε*|u|^(19:ℝ))
    (q : KFamily)
    (hslB : ∀ z ∈ Icc V 0, |partialV D (q.value D Ob rb fb) (u,z)| ≤ S*|u|^(-20:ℝ))
    (hslE : ∀ z ∈ Icc W 0, |partialV E (q.value E Oe re fe) (u,z)| ≤ S*|u|^(-20:ℝ))
    (hend : |q.value E Oe re fe (u,0)-q.scale ε*q.value D Ob rb fb (u,0)| ≤
      C*ε*|u|^(-q.weight-η)) :
    |q.value E Oe re fe (u,W)-q.scale ε*q.value D Ob rb fb (u,V)| ≤
      (C+2*S)*ε*|u|^(-q.weight-η) := by
  have variation {F : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ} {z : ℝ}
      (sol : IsDoubleNullSolution 3 Λ F O r f) (rv : ∀ p ∈ F, 0 < partialV F r p)
      (z0 : z ≤ 0) (zm : |z| ≤ |V|) (dom : ∀ y ∈ Icc z 0, (u,y) ∈ F)
      (slope : ∀ y ∈ Icc z 0, |partialV F (q.value F O r f) (u,y)| ≤ S*|u|^(-20:ℝ)) :
      |q.value F O r f (u,z)-q.value F O r f (u,0)| ≤ S*ε*|u|^(-q.weight-η) := by
    have reg := Source.chart_slice_REG z0 sol.2.1 dom (Source.kFamily_regular sol rv q)
    have H := (variation_le_integral z0 reg.1 reg.2.1 reg.2.2).trans (integral_abs_le_length z0 reg.2.2 slope)
    rw [abs_sub_comm,zero_sub,← abs_of_nonpos z0] at H
    calc
      _ ≤ |z| *(S*|u|^(-20:ℝ)) := H
      _ ≤ (ε*|u|^(19:ℝ))*(S*|u|^(-20:ℝ)) :=
        mul_le_mul_of_nonneg_right (zm.trans hnarrow) (by positivity)
      _ = S*ε*|u|^(-1:ℝ) := by
        rw [show (-1:ℝ) = 19+(-20) by norm_num,Real.rpow_add hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (by linarith only [(weight_bounds q).1,hη])) (mul_nonneg hs heps.1)
  have vE := variation he hve hw hWV hde hslE
  have vB := variation hb hvb hv le_rfl hdb hslB
  let k := q.scale ε
  let a := q.value E Oe re fe
  let b := q.value D Ob rb fb
  have vscaled : |k*(b (u,V)-b (u,0))| ≤ S*ε*|u|^(-q.weight-η) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (scale_abs_le_one q heps.1 heps.2)).trans vB
  calc
    _ = |((a (u,W)-a (u,0)) + (a (u,0)-k*b (u,0)))-k*(b (u,V)-b (u,0))| := by change |a (u,W)-k*b (u,V)| = _; congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add vE hend) vscaled).trans_eq (by ring)))

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_familiesFromEndpoint
