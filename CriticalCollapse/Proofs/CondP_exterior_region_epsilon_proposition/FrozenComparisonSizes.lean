module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FiniteBackground
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonBootstrapC1

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 Elem Geom DoubleNull

/-- One incoming cutoff realizes the smallness condition used to recover
two-sided radius bounds from the additive weighted estimates. -/
theorem exteriorComparison_smallRadius {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) :
    ∃ U ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioc 0 U, C*x^(q+1) ≤ 1/4 := by
  let U := min 1 ((1/4)/C)
  refine ⟨U,⟨lt_min one_pos (div_pos (by norm_num) hC),min_le_left _ _⟩,?_⟩
  intro x hx
  have power := Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans (min_le_left _ _)) (le_add_of_nonneg_left hq : (1:ℝ) ≤ q+1)
  rw [Real.rpow_one] at power
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp (power.trans (hx.2.trans (min_le_right _ _)))

/-- Extract the comparison bootstrap's within-domain size hypotheses on the
exterior of the supplied standing background. -/
theorem exteriorComparison_backgroundSize {n : ℕ} {Λ a V₀ A C : ℝ}
    {O r f OV rV fV OB R F : ℝ × ℝ → ℝ} (hV : 0 < V₀) (hA : 0 < A) (hAC : A ≤ C)
    (bg : IsSection3to5Background n (b0c n) Λ a V₀ A O r f OV rV fV)
    (eO : EqOn OB OV (regionExt a V₀)) (eR : EqOn R rV (regionExt a V₀))
    (eF : EqOn F fV (regionExt a V₀))
    (sol : IsDoubleNullSolution 3 Λ (regionExt a V₀) OB R F)
    {p : ℝ × ℝ} (hp : p ∈ regionExt a V₀)
    (small : C*|p.1|^(b0c n^2+1) ≤ 1/4)
    (slope : C⁻¹*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) R p) :
    exteriorComparisonSizeRows (b0c n^2) (max 4 (max C (|Λ| * C * (3/8)))) (regionExt a V₀) OB R F p := by
  have hC := hA.trans_le hAC
  obtain ⟨_,_,_,fu,fv,_,r0,u0,_,rv,_,_,ol,oh,_,lv,_⟩ :=
    exteriorFinite_exteriorRows hV bg eO eR eF p hp
  have up {v w : ℝ} (h : v ≤ A*w) (hw : 0 ≤ w) := h.trans (mul_le_mul_of_nonneg_right hAC hw)
  apply exteriorComparison_sizeRows_of_weighted hC sol hp hp.2.1.ne small
  · simpa only [abs_of_neg hp.2.1,neg_div,sub_neg_eq_add] using up r0 (by positivity)
  · exact up u0 (by positivity)
  · exact slope
  · have H := up (rv 1 (by decide)) (by positivity)
    simpa only [Nat.cast_one,one_mul,Function.iterate_one,show b0c n^2+1+1 = b0c n^2+2 by ring] using (le_abs_self _).trans H
  · exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hC hA).mpr hAC) (by positivity)).trans ol
  · exact up oh (by positivity)
  · simpa only [Real.rpow_neg_one] using up fu (by positivity)
  · intro j hj
    exact ⟨up (fv j hj.1 (by have := hj.2; omega)) (by positivity),
      up (lv j hj.1 (by have := hj.2; omega)) (by positivity)⟩
  · intro i hi
    exact up (rv i (by have := hi.2; omega)) (by positivity)

/-- Size rows on the perturbed rectangle in exactly the full derivative
carrier used by the frozen estimates. -/
theorem exteriorComparison_perturbedSize {Λ q A C : ℝ} {P : Set (ℝ × ℝ)}
    {O R F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hA : 0 < A) (hAC : A ≤ C)
    (sol : IsDoubleNullSolution 3 Λ P O R F) (hp : p ∈ P) (hu : p.1 < 0) :
    let x := |p.1|
    let L := fun z => Real.log (O z)
    C*x^(q+1) ≤ 1/4 →
    (|R p - -p.1/2| ≤ A*x^(q+2) ∧
      |partialU P R p+1/2| ≤ A*x^(q+1) ∧
      A⁻¹*x^(q+2) ≤ partialV P R p ∧ partialV P R p ≤ A*x^(q+2) ∧
      |R p| ≤ A*x ∧ |partialV P R p| ≤ A*x^(q+2) ∧
      |partialV P (partialV P R) p| ≤ A*x^(2*(q+1)+1) ∧
      |partialV P (partialV P (partialV P R)) p| ≤ A*x^(3*(q+1)+1) ∧
      |partialV P (partialV P (partialV P (partialV P R))) p| ≤ A*x^(4*(q+1)+1) ∧
      A⁻¹*x^q ≤ O p ∧ O p ≤ A*x^q ∧
      |partialV P L p| ≤ A*x^(q+1) ∧ |partialV P (partialV P L) p| ≤ A*x^(2*(q+1)) ∧
      |partialV P (partialV P (partialV P L)) p| ≤ A*x^(3*(q+1)) ∧
      |partialV P F p| ≤ A*x^(q+1) ∧ |partialV P (partialV P F) p| ≤ A*x^(2*(q+1)) ∧
      |partialV P (partialV P (partialV P F)) p| ≤ A*x^(3*(q+1)) ∧
      |partialU P F p| ≤ A*x^(-1:ℝ)) →
    exteriorComparisonSizeRows q (max 4 (max C (|Λ| * C * (3/8)))) P O R F p := by
  intro x L small h
  obtain ⟨r,u,lo,hi,_,v,v₂,v₃,_,ol,oh,l₁,l₂,_,f₁,f₂,_,fu⟩ := h
  have hC := hA.trans_le hAC
  have hx : 0 ≤ x := abs_nonneg _
  have up {z w : ℝ} (h : z ≤ A*w) (hw : 0 ≤ w) := h.trans (mul_le_mul_of_nonneg_right hAC hw)
  have low {z w : ℝ} (h : A⁻¹*w ≤ z) (hw : 0 ≤ w) := (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hC hA).mpr hAC) hw).trans h
  apply exteriorComparison_sizeRows_of_weighted hC sol hp hu.ne small
  · change |R p-x/2| ≤ _
    exact (show |R p-x/2| ≤ A*x^(q+2) by simpa only [x,abs_of_neg hu] using r).trans
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hx _))
  · exact up u (by positivity)
  · exact low lo (by positivity)
  · exact up hi (by positivity)
  · exact low ol (by positivity)
  · exact up oh (by positivity)
  · exact up fu (by positivity)
  · intro j hj
    obtain ⟨h1,h2⟩ := hj
    interval_cases j <;> simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,Function.iterate_one,Function.iterate_succ_apply',Function.iterate_zero_apply]
    · exact ⟨up f₁ (by positivity),up l₁ (by positivity)⟩
    · exact ⟨up f₂ (by positivity),up l₂ (by positivity)⟩
  · intro i hi'
    obtain ⟨h1,h2⟩ := hi'
    interval_cases i <;> simp only [Nat.cast_one,Nat.cast_ofNat,one_mul,Function.iterate_one,Function.iterate_succ_apply',Function.iterate_zero_apply]
    · simpa only [show q+1+1 = q+2 by ring] using up v (by positivity)
    · exact up v₂ (by positivity)
    · exact up v₃ (by positivity)

theorem exteriorComparison_sizeRows_on_ambient {Λ q CS : ℝ} {D E : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSub : E ⊆ D) (hE : UniqueDiffOn ℝ E)
    {p : ℝ × ℝ} (hp : p ∈ E)
    (hRows : exteriorComparisonSizeRows q CS E Ω r φ p) :
    exteriorComparisonSizeRows q CS D Ω r φ p := by
  have hP := hSub hp
  have hr := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hLog := hSol.2.2.1.log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  have hrU := Model2.partialU_subset hSub hE hp (hr.differentiableOn (by decide) _ hP)
  have hrV := Model2.partialV_subset hSub hE hp (hr.differentiableOn (by decide) _ hP)
  have hφU := Model2.partialU_subset hSub hE hp (hφ.differentiableOn (by decide) _ hP)
  have hComm : partialU E (partialV E r) p = partialU D (partialV D r) p := by
    calc
      _ = partialU E (partialV D r) p := partialU_congr
        (fun z hz => Model2.partialV_subset hSub hE hz (hr.differentiableOn (by decide) z (hSub hz))) hp
      _ = _ := Model2.partialU_subset hSub hE hp
        ((DoubleNull.contDiffOn_partialV (n := 3) hr hSol.2.1).differentiableOn (by decide) _ hP)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := hRows
  refine ⟨h₁,h₂,?_,?_,?_,?_,h₇,h₈,?_,?_,?_,?_⟩
  · simpa only [hrU] using h₃
  · simpa only [hrU] using h₄
  · simpa only [hrV] using h₅
  · simpa only [hrV] using h₆
  · simpa only [hφU] using h₉
  · intro j hj
    rw [← CovRootA.iteratePartialV_subset hSub hSol.2.1 hE j (hφ.of_le (by
      exact_mod_cast (hj.2.trans (by decide : (2 : ℕ) ≤ 3)))) hp,
      ← CovRootA.iteratePartialV_subset hSub hSol.2.1 hE j (hLog.of_le (by
        exact_mod_cast (hj.2.trans (by decide : (2 : ℕ) ≤ 3)))) hp]
    exact h₁₀ j hj
  · intro i hi
    rw [← CovRootA.iteratePartialV_subset hSub hSol.2.1 hE i (hr.of_le (by
      exact_mod_cast (hi.2.trans (by decide : (3 : ℕ) ≤ 4)))) hp]
    exact h₁₁ i hi
  · simpa only [hComm] using h₁₂

end CriticalCollapse.Cond
