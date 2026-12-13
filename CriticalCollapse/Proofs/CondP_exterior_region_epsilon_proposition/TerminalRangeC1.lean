module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FirstStripSources
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi

@[expose] public section

namespace CriticalCollapse.Cond
open Set DoubleNull Gt36

private theorem outgoing_variation {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u w A : ℝ}
    (hw : 0 ≤ w) (hf : DifferentiableOn ℝ f D) (hm : MapsTo (fun z => (u,z)) (Icc 0 w) D)
    (hd : ∀ z ∈ Icc 0 w, |partialV D f (u,z)| ≤ A) :
    |f (u,w)-f (u,0)| ≤ A*w := by
  have h := (convex_Icc (0:ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => GammaCe.trace_hasDerivWithinAt hm (hf _ (hm hz)))
    (fun z hz => by simpa only [Real.norm_eq_abs] using hd z hz)
    (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hw] using h

private theorem weighted_pair {v v₀ b b₀ s A E x w : ℝ}
    (hs : |s| ≤ 1) (h₁ : |v-v₀| ≤ A*w) (h₂ : |b-b₀| ≤ E*w) (h₃ : |v₀-s*b₀| ≤ x) :
    |v-s*b| ≤ x+(A+E)*w := by
  calc
    _ = |(v-v₀)+(v₀-s*b₀)-s*(b-b₀)| := by congr 1; ring
    _ ≤ (|v-v₀|+|v₀-s*b₀|)+|s*(b-b₀)| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ _ := by
      rw [abs_mul]
      have h := (mul_le_of_le_one_left (abs_nonneg (b-b₀)) hs).trans h₂
      linarith only [h₁,h,h₃]

/-- On a small-power incoming slice, the two sharp zero-label differences
give all four printed first-order comparisons. The mixed scalar slope on
the attained solution comes from its first radial derivative in Bondi coordinates. -/
theorem exteriorComparison_terminalRangeC1 {q α A B L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hL : 0 < L) (hq : 1-α ≤ q) :
    ∃ C > 0, ∀ {Λ u w ε η : ℝ} {D T : Set (ℝ × ℝ)} {O r φ Ot rt ft : ℝ × ℝ → ℝ},
      let x := |u|
      0 < x → x ≤ 1 → w ∈ Icc 0 1 → ε ∈ Icc 0 1 → x^η ≤ ε →
      IsDoubleNullSolution 3 Λ D O r φ → IsDoubleNullSolution 3 Λ T Ot rt ft →
      (∀ z ∈ Icc 0 w, (u,z) ∈ D ∩ closure (interior D) ∧ (u,z) ∈ T) →
      (∀ z ∈ Icc 0 w, |partialU D (partialV D r) (u,z)| ≤ B*x^(q+1) ∧
        |partialU D (partialV D φ) (u,z)| ≤ B*x^q ∧
        0 < partialV T rt (u,z) ∧ partialV T rt (u,z) ≤ A*x^(q+2) ∧
        |bondiDr1 T rt (bondiGammabar T rt) (u,z)| ≤ A*x^(-1:ℝ) ∧
        |bondiDr1 T rt (partialU T ft) (u,z)| ≤ A*x^(-2:ℝ)) →
      |rt (u,w)-x/2| ≤ A*x^(q+2) → |r (u,w)-x/2| ≤ B*x^(q+2) →
      |partialV T ft (u,w)| ≤ A*x^(q+1) → |partialV D φ (u,w)| ≤ B*x^(q+1) →
      |bondiGammabar T rt (u,0)-bondiGammabar D r (u,0)| ≤ L*ε*x^(2-η) →
      |partialU T ft (u,0)-(1-ε)*partialU D φ (u,0)| ≤ L*ε*x^(1-α-η) →
      |rt (u,w)-r (u,w)| ≤ C*ε*x^(q+2-η) ∧
      |partialU T rt (u,w)-partialU D r (u,w)| ≤ C*ε*(x^(2-η)+w*x^(q+1-η)) ∧
      |partialU T ft (u,w)-(1-ε)*partialU D φ (u,w)| ≤ C*ε*x^(1-α-η) ∧
      |partialV T ft (u,w)-(1-ε)*partialV D φ (u,w)| ≤ C*ε*x^(q+1-η) := by
  let C := L+A+B+A^2+2*B
  have HC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,HC,?_⟩
  intro Λ u w ε η D T O r φ Ot rt ft x hx hx1 hw he hsmall ds ts hm sizes hrT hr hfT hf edgeG edgeF
  have hε0 := he.1
  have hw0 := hw.1
  have hfac : |1-ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he.2)]; linarith only [he.1]
  have absorb (k : ℝ) : x^k ≤ ε*x^(k-η) := by
    calc
      _ = x^η*x^(k-η) := by rw [← Real.rpow_add hx]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx.le _)
  have bg {f : ℝ × ℝ → ℝ} (reg : ContDiffOn ℝ 2 f D) {k : ℝ}
      (hd : ∀ z ∈ Icc 0 w, |partialU D (partialV D f) (u,z)| ≤ B*x^k) :=
    outgoing_variation hw.1 ((contDiffOn_partialU (n := 1) reg ds.2.1).differentiableOn (by decide))
      (fun z hz => (hm z hz).1.1) (fun z hz => by
        rw [← partialU_partialV_comm reg ds.2.1 (hm z hz).1.1 (hm z hz).1.2]; exact hd z hz)
  have rVar := bg (ds.2.2.2.1.of_le (by decide)) (fun z hz => (sizes z hz).1)
  have fVar := bg (ds.2.2.2.2.1.of_le (by decide)) (fun z hz => (sizes z hz).2.1)
  have pert {f : ℝ × ℝ → ℝ} (reg : DifferentiableOn ℝ f T) {k : ℝ}
      (hd : ∀ z ∈ Icc 0 w, |bondiDr1 T rt f (u,z)| ≤ A*x^k) :
      |f (u,w)-f (u,0)| ≤ (A^2*x^(k+(q+2)))*w := by
    apply outgoing_variation hw.1 reg (fun z hz => (hm z hz).2)
    intro z hz
    obtain ⟨_,_,pos,upper,_⟩ := sizes z hz
    have h := hd z hz
    simp only [bondiDr1,abs_div,abs_of_pos pos,div_le_iff₀ pos] at h
    apply h.trans
    calc
      _ ≤ (A*x^k)*(A*x^(q+2)) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by rw [Real.rpow_add hx k (q+2)]; ring
  have gVar := pert (f := bondiGammabar T rt)
    (((contDiffOn_partialU (n := 2) (ts.2.2.2.1.of_le (by decide)) ts.2.1).differentiableOn (by decide)).const_mul (-2))
    (fun z hz => (sizes z hz).2.2.2.2.1)
  have nVar := pert ((contDiffOn_partialU (n := 2) ts.2.2.2.2.1 ts.2.1).differentiableOn (by decide))
    (fun z hz => (sizes z hz).2.2.2.2.2)
  rw [show (-1:ℝ)+(q+2)=q+1 by ring] at gVar
  rw [show (-2:ℝ)+(q+2)=q by ring] at nVar
  have rg : |bondiGammabar D r (u,w)-bondiGammabar D r (u,0)| ≤ (2*B*x^(q+1))*w := by
    simp only [bondiGammabar,← mul_sub,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
    linarith only [rVar]
  have gShift := weighted_pair (s := 1) (by norm_num) gVar rg (by simpa only [one_mul] using edgeG)
  simp only [one_mul,bondiGammabar,← mul_sub,abs_mul,show |(-2:ℝ)| = 2 by norm_num] at gShift
  have nShift := weighted_pair hfac nVar fVar edgeF
  have ab (k : ℝ) : A*x^k+B*x^k ≤ C*ε*x^(k-η) := by
    calc
      _ = (A+B)*x^k := (add_mul _ _ _).symm
      _ ≤ (A+B)*(ε*x^(k-η)) := mul_le_mul_of_nonneg_left (absorb k) (by positivity)
      _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hL,hB,sq_nonneg A]) (by positivity)
  have xq := Real.rpow_le_rpow_of_exponent_ge hx hx1 hq
  have pos₁ : 0 ≤ w*(ε*x^(q+1-η)) := by positivity
  have pos₂ : 0 ≤ ε*x^(2-η) := by positivity
  have pos₃ : 0 ≤ ε*x^(1-α-η) := by positivity
  refine ⟨(abs_sub_le _ (x/2) _).trans ((add_le_add hrT (by rwa [abs_sub_comm])).trans (ab _)),?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (absorb (q+1)) hw.1)
        (show 0 ≤ A^2+2*B by positivity)
    have d := mul_le_mul_of_nonneg_right (show L ≤ C by dsimp [C]; nlinarith only [hA,hB,sq_nonneg A]) pos₂
    have e := mul_le_mul_of_nonneg_right (show A^2+2*B ≤ C by dsimp [C]; linarith only [hL,hA,hB]) pos₁
    nlinarith only [gShift,h,d,e,abs_nonneg (partialU T rt (u,w)-partialU D r (u,w))]
  · have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.rpow_nonneg hx.le q) hw.2)
        (show 0 ≤ A^2+B by positivity)
    have j := mul_le_mul_of_nonneg_left (xq.trans (absorb (1-α))) (show 0 ≤ A^2+B by positivity)
    have d := mul_le_mul_of_nonneg_right (show L+A^2+B ≤ C by dsimp [C]; linarith only [hA,hB]) pos₃
    nlinarith only [nShift,h,j,d]
  · exact (abs_sub _ _).trans ((add_le_add hfT (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hfac).trans hf)).trans (ab _))

end CriticalCollapse.Cond
