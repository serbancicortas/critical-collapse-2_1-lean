module

public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly
public import CriticalCollapse.Proofs.RrChainB.OutgoingAnomalyMajorant

@[expose] public section

namespace CriticalCollapse.Cond

open Set GammaCe RrChainB RrChainC

set_option autoImplicit false

/-- The chart Jacobian on a single matching fibre uses only the
anomaly on the closed cone and its constant extension below the seam. -/
theorem rrF1RI_matchingFibreChart {a z eps Λ m l t N B : ℝ}
    (D : NonCollapsingSolutionData a z eps Λ)
    (hz : z < 0) (htz : t ≤ z) (hl : l ≤ a) (hlt : l < t)
    (hlSide : t ≤ a ∨ l = a) (hm : 1 ≤ m) (hmN : m ≤ N) (hB : 0 ≤ B) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let W := P t
    let X := |W|
    let v := outgoingPowerInverse m
    let I := Icc a z
    let J := Icc (P l) W
    let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
    let h₁ := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
    let h₂ := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
        partialV D.domain D.radius (a,v)-
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
    let E := fun W => if P a < W then H (v W) else H (v (P a))
    let F := renormalizedV E (P z)
    (∀ y ∈ I, 0 ≤ H y) →
    (a < t → |h₁ t| ≤ B*X*|t|⁻¹ ∧ |h₂ t| ≤ B*X*|t|^(-2:ℝ)) →
    (∀ x ∈ J, HasDerivWithinAt F (Real.exp (E x)) J x) ∧
    ContDiffOn ℝ 2 E J ∧ 0 ≤ E W ∧
    |derivWithin E J W| ≤ 8*N^2*B ∧
    |iteratedDerivWithin 2 E J W| ≤ (8*N^2*B)/X := by
  intro P W X v I J H h₁ h₂ E F hH hJets
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hN : 0 ≤ N := hm0.le.trans hmN
  have ha := D.hab.trans hz
  have ht := htz.trans_lt hz
  have hl0 := hl.trans_lt ha
  have hneg (y : ℝ) (hy : y < 0) : P y < 0 :=
    neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne) _)
  have hPm : StrictMonoOn P (Iio (0:ℝ)) := by
    intro x hx y hy hxy
    apply neg_lt_neg
    rw [abs_of_neg hx,abs_of_neg hy]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity)
  have hPW : P l < W := hPm hl0 ht hlt
  have hPaZ : P a < P z := hPm ha hz D.hab
  have hWz : W ≤ P z := hPm.monotoneOn ht hz htz
  have hPlPa : P l ≤ P a := hPm.monotoneOn hl0 ha hl
  have hX : 0 < X := abs_pos.mpr (hneg t ht).ne
  have hX' : X = -W := abs_of_neg (hneg t ht)
  have hvW : v W = t := rrF1ChDef_powerInverse_left hm0 ht
  have hva : v (P a) = a := rrF1ChDef_powerInverse_left hm0 ha
  have hq : X^(2*m) = |t| := by
    change (|-|t|^(1/(2*m))|)^(2*m) = _
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _),show 1/(2*m)*(2*m)=1 by field_simp,Real.rpow_one]
  have hRight := rrF1T2_matchingConePowerAnomaly D hz hm0
  have hS : ContDiffOn ℝ 3 E (Icc (P a) (P z)) := hRight.1
  have hEL : EqOn E (fun _ => H (v (P a))) (Icc (P l) (P a)) :=
    fun _ hx => ite_eq_right (not_lt.mpr hx.2)
  have hLeft : ContDiffOn ℝ 3 E (Icc (P l) (P a)) := contDiffOn_const.congr hEL
  have hcont : ContinuousOn E (Icc (P l) (P z)) := by
    rw [← Icc_union_Icc_eq_Icc hPlPa hPaZ.le]
    exact hLeft.continuousOn.union_of_isClosed hS.continuousOn isClosed_Icc isClosed_Icc
  have hF : ∀ x ∈ J, HasDerivWithinAt F (Real.exp (E x)) J x := fun x hx =>
    (rrF1ChDef_hasDerivWithinAt hcont ⟨hx.1,hx.2.trans hWz⟩).mono
      (Icc_subset_Icc le_rfl hWz)
  have hWJ : W ∈ J := ⟨hPW.le,le_rfl⟩
  refine ⟨hF,?_⟩
  have hcoef : 0 ≤ 8*N^2*B := by positivity
  rcases lt_or_ge a t with hat | hta
  · have hla := hlSide.resolve_left (not_le.mpr hat)
    have hsub : J ⊆ Icc (P a) (P z) := by rw [← hla]; exact Icc_subset_Icc le_rfl hWz
    have hE₀ : 0 ≤ E W := by
      change 0 ≤ if P a < W then H (v W) else H (v (P a))
      rw [ite_eq_left (hPm ha ht hat),hvW]
      exact hH t ⟨hat.le,htz⟩
    refine ⟨(hS.mono hsub).of_le (by norm_num),hE₀,?_⟩
    obtain ⟨j₁,j₂,_⟩ := hRight.2 W (hsub hWJ)
    have hDer : derivWithin E J W = derivWithin E (Icc (P a) (P z)) W :=
      derivWithin_subset hsub (uniqueDiffOn_Icc hPW W hWJ)
        (hS.differentiableOn (by norm_num) W (hsub hWJ))
    have hDer₂ : iteratedDerivWithin 2 E J W = iteratedDerivWithin 2 E (Icc (P a) (P z)) W := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hPW)
        (uniqueDiffOn_Icc hPaZ) (hS.of_le (by norm_num)) hWJ]
    rw [hDer,hDer₂]
    change derivWithin E (Icc (P a) (P z)) W = 2*m*(-W)^(2*m-1)*h₁ (v W) at j₁
    change iteratedDerivWithin 2 E (Icc (P a) (P z)) W =
      -(2*m)*(2*m-1)*(-W)^(2*m-2)*h₁ (v W)+(2*m*(-W)^(2*m-1))^2*h₂ (v W) at j₂
    rw [← hX',hvW] at j₁ j₂
    rw [j₁,j₂]
    have htAbs : 0 < |t| := abs_pos.mpr ht.ne
    have hj : 0 ≤ 2*m*X^(2*m-1) := by positivity
    have ho := rrF1ChDef_powerAnomalyIdentities (q := 2*m) (t := 1-(2*m)⁻¹)
      (s := 0) hX (by field_simp [ne_of_gt (show 0 < 2*m by positivity)]; ring)
    have hz₁ : X*(2*m*X^(2*m-1)) = (2*m)*|t| := ho.2.1.trans (by rw [hq])
    have hz₂ : X*((2*m)*(2*m-1)*X^(2*m-2)) = (2*m-1)*(2*m*X^(2*m-1)) := ho.2.2
    have h₁b : |2*m*X^(2*m-1)*h₁ t| ≤ (2*m)*B := by
      rw [abs_mul,abs_of_nonneg hj]
      calc
        _ ≤ (2*m*X^(2*m-1))*(B*X*|t|⁻¹) := mul_le_mul_of_nonneg_left (hJets hat).1 hj
        _ = _ := by rw [show (2*m*X^(2*m-1))*(B*X*|t|⁻¹) =
          B*(X*(2*m*X^(2*m-1)))*|t|⁻¹ by ring,hz₁]; field_simp
    have h₂a : X*|-(2*m)*(2*m-1)*X^(2*m-2)*h₁ t| ≤ (2*m-1)*((2*m)*B) := by
      rw [abs_mul,show -(2*m)*(2*m-1)*X^(2*m-2) = -((2*m)*(2*m-1)*X^(2*m-2)) by ring,
        abs_neg, abs_of_nonneg (by
          have : 0 ≤ 2*m-1 := by linarith only [hm]
          positivity : 0 ≤ (2*m)*(2*m-1)*X^(2*m-2)),← mul_assoc,hz₂]
      rw [mul_assoc, ← abs_of_nonneg hj,← abs_mul]
      exact mul_le_mul_of_nonneg_left h₁b (by linarith only [hm])
    have h₂b : X*|(2*m*X^(2*m-1))^2*h₂ t| ≤ (2*m)^2*B := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ X*((2*m*X^(2*m-1))^2*(B*X*|t|^(-2:ℝ))) := by gcongr; exact (hJets hat).2
        _ = _ := by
          rw [show X*((2*m*X^(2*m-1))^2*(B*X*|t|^(-2:ℝ))) =
            (X*(2*m*X^(2*m-1)))^2*B*|t|^(-2:ℝ) by ring, hz₁,
            Real.rpow_neg htAbs.le,show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast]
          field_simp
    have h₁N : (2*m)*B ≤ 8*N^2*B := by
      have H : (2*m) ≤ 8*N^2 := by nlinarith only [hm,hmN,sq_nonneg (N-1)]
      exact mul_le_mul_of_nonneg_right H hB
    refine ⟨h₁b.trans h₁N, (le_div_iff₀ hX).2 ?_⟩
    rw [mul_comm _ X]
    calc
      _ ≤ X*|-(2*m)*(2*m-1)*X^(2*m-2)*h₁ t|+X*|(2*m*X^(2*m-1))^2*h₂ t| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hX.le
      _ ≤ (2*m-1)*((2*m)*B)+(2*m)^2*B := add_le_add h₂a h₂b
      _ ≤ 8*N^2*B := by
        have H : (2*m-1)*(2*m)+(2*m)^2 ≤ 8*N^2 := by
          nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hmN) (show 0 ≤ N+m by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right H hB]
  · have hsub : J ⊆ Icc (P l) (P a) := Icc_subset_Icc le_rfl (hPm.monotoneOn ht ha hta)
    have heq : EqOn E (fun _ => H (v (P a))) J := hEL.mono hsub
    have h0 : 0 ≤ E W := by rw [heq hWJ,hva]; exact hH a ⟨le_rfl,D.hab.le⟩
    refine ⟨(hLeft.mono hsub).of_le (by norm_num),h0,?_⟩
    rw [derivWithin_congr heq (heq hWJ),iteratedDerivWithin_congr heq hWJ]
    simp only [derivWithin_fun_const,derivWithin_zero,Pi.zero_apply,iteratedDerivWithin_succ,
      iteratedDerivWithin_zero,abs_zero]
    exact ⟨hcoef, div_nonneg hcoef hX.le⟩

end CriticalCollapse.Cond
