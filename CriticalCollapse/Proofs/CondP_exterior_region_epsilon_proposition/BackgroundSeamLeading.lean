module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonEdge
public import CriticalCollapse.Proofs.Prio10.StandingBackgroundSlopes

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem Gt36 Rrx294 DoubleNull

private theorem variation_to_zero {S : Set (ℝ × ℝ)} {u v M : ℝ}
    {f : ℝ × ℝ → ℝ} (hv : v ≤ 0)
    (hm : MapsTo (fun z => (u,z)) (Icc v 0) S) (hf : DifferentiableOn ℝ f S)
    (hd : ∀ z ∈ Icc v 0, |partialV S f (u,z)| ≤ M) :
    |f (u,v)-f (u,0)| ≤ M*|v| := by
  have h := (convex_Icc v 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => GammaCe.trace_hasDerivWithinAt hm (hf _ (hm hz)))
    (fun z hz => by simpa only [Real.norm_eq_abs] using hd z hz)
    (right_mem_Icc.mpr hv) (left_mem_Icc.mpr hv)
  simpa only [Real.norm_eq_abs,sub_zero] using h

/-- Uniform leading terms at the old negative seam of the supplied background.
The zeroth, nth, and first fractional powers of the strip width are evaluated
before the perturbation is chosen. -/
theorem exteriorBackground_fixedSeamLeading {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U VStar e A : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < VStar ∧ 0 < e ∧ e ≤ 1/16 ∧ 0 < A ∧
    ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar, ∀ O r φ : ℝ × ℝ → ℝ,
      let D := b0P n a V₀
      IsDoubleNullSolution 3 Λ D O r φ →
      HasCenterData (b0D a) (phiCenterLog (b0c n)) (B0x287.paperLapse n O)
        (r ∘ toUV n) (φ ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min e (eps1 a)), ∀ u ∈ Icc a (uEps ε),
        let v := epsilonVSeam n (b0c n) Λ ε
        |bondiGammabar D r (u,v) - 1| ≤ A*|u|^2 ∧
        abs (partialU D φ (u,v) - b0c n/|u|) ≤ A*|u|^(1-b0alpha n) := by
  obtain ⟨UB,VStar,B,hUB,hV,hB,edge⟩ := exteriorComparison_backgroundLeadingEdge n hn hΛ
  obtain ⟨US,hUS,hUS1,e,he,he16,C,hC,K,hK,slopes⟩ := Prio10.bd_standing_background_slopes_and_width hn hΛ
  let A := max (2*B+C*K) (B+C*(K+2*K^n))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨min UB US,VStar,e,A,lt_min hUB hUS,(min_le_right _ _).trans hUS1,hV,he,he16,
    lt_of_lt_of_le (by positivity : 0 < 2*B+C*K) (le_max_left _ _),?_⟩
  intro a ha V₀ hV₀ O r φ D sol cen ε hε u hu v
  obtain ⟨width,row⟩ := slopes a ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ V₀ hV₀.1 sol cen
    ε hε.1 (hε.2.le.trans (min_le_left _ _)) (hε.2.trans_le (min_le_right _ _))
  have ht := uEps_neg hε.1
  have hu0 := hu.2.trans_lt ht
  obtain ⟨gr,sc⟩ := edge a ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩ V₀ hV₀ O r φ sol cen
    u ⟨hu.1,hu0⟩
  let x := |u|
  let q := b0c n^2
  let α := b0alpha n
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hx1 : x ≤ 1 := by dsimp [x]; rw [abs_of_neg hu0]; linarith only [ha.1,hu.1,min_le_right UB US,hUS1]
  have htx : |uEps ε| ≤ x := by dsimp [x]; rw [abs_of_neg hu0,abs_of_neg ht]; exact neg_le_neg hu.2
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq := b0Par_c_sq n hn
  have hlo : 7/8 ≤ q := (b0Par_c_sq_mem n hn).1.1
  have hahi : 3/2 ≤ α := by change 3/2 ≤ q*(q+1); nlinarith only [hlo,sq_nonneg (q-7/8)]
  have hq0 : 0 ≤ q := sq_nonneg _
  have hce : NCData.cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (by linarith only [(hε.2.le.trans (min_le_left _ _)).trans he16]) (b0Par_c_pos n hn).ne'
  have hv : v < 0 := b0Vchart_neg (NCData.vCurveEps_neg _ _ _ _ hΛ hce ht)
  have hW : |v| ≤ K*x^(1/(n:ℝ)) := width.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htx (by positivity)) hK0)
  have hWK : |v| ≤ K := hW.trans (mul_le_of_le_one_right hK0 (Real.rpow_le_one hx.le hx1 (by positivity)))
  have hWn : |v|^n ≤ 2*K^n*x^((q+2)/2) := width.2.1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htx (by positivity)) (by positivity))
  have hR {k l : ℝ} (h : l ≤ k) := Real.rpow_le_rpow_of_exponent_ge hx hx1 h
  have hGpow : x^(q+1)*|v| ≤ K*x^2 := by
    calc
      _ ≤ x^(q+1)*(K*x^(1/(n:ℝ))) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = K*x^(q+1+1/(n:ℝ)) := by rw [Real.rpow_add hx (q+1) (1/(n:ℝ))]; ring
      _ ≤ K*x^(2:ℝ) := by
        apply mul_le_mul_of_nonneg_left (hR _) hK0
        change 2 ≤ b0c n^2+1+1/(n:ℝ)
        rw [hq]; field_simp; linarith
      _ = _ := by norm_num
  have hSpow : (x^q+|v|^(n-1)*x^(-3/2:ℝ))*|v| ≤ (K+2*K^n)*x^(1-α) := by
    have eN : |v|^(n-1)*|v| = |v|^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hp := mul_le_mul_of_nonneg_right hWn (by positivity : 0 ≤ x^(-3/2:ℝ))
    rw [mul_assoc,← Real.rpow_add hx] at hp
    have h₂ := hp.trans (mul_le_mul_of_nonneg_left (hR (show 1-α ≤ (q+2)/2+(-3/2) by linarith only [hahi,hq0])) (by positivity))
    have h₁ := mul_le_mul hWK (hR (show 1-α ≤ q by linarith only [hahi,hq0])) (by positivity) hK0
    calc
      _ = |v| * x^q + |v|^n*x^(-3/2:ℝ) := by rw [← eN]; ring
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (add_mul _ _ _).symm
  have hm : MapsTo (fun z => (u,z)) (Icc v 0) D := fun z hz => (row u hu z hz).1
  have dg := variation_to_zero hv.le hm
    (f := bondiGammabar D r) (((contDiffOn_partialU (n := 2) (sol.2.2.2.1.of_le (by decide)) sol.2.1).differentiableOn (by decide)).const_mul (-2))
    (fun z hz => (row u hu z hz).2.1)
  have ds := variation_to_zero hv.le hm
    ((contDiffOn_partialU (n := 2) sol.2.2.2.2.1 sol.2.1).differentiableOn (by decide))
    (M := C*(x^q+|v|^(n-1)*x^(-3/2:ℝ))) (by
      intro z hz
      apply ((row u hu z hz).2.2).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      simpa only [abs_of_nonpos hz.2,abs_of_neg hv,neg_le_neg_iff] using hz.1)
  have g0 : |bondiGammabar D r (u,0)-1| ≤ 2*(B*x^2) := by
    rw [bondiGammabar,show -2*partialU D r (u,0)-1 = -2*(partialU D r (u,0)+1/2) by ring,abs_mul,
      show |(-2:ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left gr (by norm_num)
  have dg' := dg.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGpow hC.le :
    C*x^(q+1)*|v| ≤ C*(K*x^2))
  have ds' := ds.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSpow hC.le :
    C*(x^q+|v|^(n-1)*x^(-3/2:ℝ))*|v| ≤ C*((K+2*K^n)*x^(1-α)))
  constructor
  · calc
      _ ≤ _ := abs_sub_le _ (bondiGammabar D r (u,0)) _
      _ ≤ _ := add_le_add dg' g0
      _ = (2*B+C*K)*x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · calc
      _ ≤ _ := abs_sub_le _ (partialU D φ (u,0)) _
      _ ≤ _ := add_le_add ds' sc
      _ = (B+C*(K+2*K^n))*x^(1-α) := by change _ + B*x^(1-α) = _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CriticalCollapse.Cond
