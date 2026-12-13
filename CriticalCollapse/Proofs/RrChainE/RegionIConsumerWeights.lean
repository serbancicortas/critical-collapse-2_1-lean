module

public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set NCData Elem Rrx294 RrChainA

/-- RR-F1-RI I-1/I-4 (RR-F1-DOWNSTREAM §2.1, step 3).
The lapse derivative anomaly is controlled in both crude derivative
weights on the actual epsilon region. The coefficient is chosen before
the cone and epsilon. The inputs are the local H1/H2 and crude lapse
slope rows, so this is the weight comparison within the consumer proof. -/
theorem rrF1RI_crudeLapseWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K > 0, ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps,
      ∀ h1 h2 ell : ℝ,
      |h1| ≤ A*eps*|uEps eps|^(c^2+2)*|p.2|^(-c^2-1) →
      |h2| ≤ A*eps*|uEps eps|^(c^2+2)*|p.2|^(-c^2-2) →
      |ell| ≤ B*|p.2|⁻¹ →
      |h1| ≤ K*eps*|uEps eps|^(2-c^2*(c^2+1))*|p.2|⁻¹ ∧
      |h2+2*h1*ell+h1^2| ≤ K*eps*|uEps eps|^(2-c^2*(c^2+1))*|p.2|^(-2 : ℝ) := by
  obtain ⟨C,hC,hAbsorb⟩ := rrF1L1_actualAbsorptionWeight hn hΛ
  let K := A*C+2*(A*C)*B+(A*C)^2+1
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K,hK,?_⟩
  intro c eps uIn hc he he16 p hp h1 h2 ell hh1 hh2 hell
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := by
    have hShift := rrP_parameterShifts hc0 hc1 he.le he16
    exact sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hu := hp.2.1.trans_lt (uEps_neg he)
  have hv := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hu)
  let w := |p.2|
  let F := |uEps eps|^(2-c^2*(c^2+1))
  let E := eps*F
  have hw : 0 < w := abs_pos.mpr hv.ne
  have hE : 0 ≤ E := by
    dsimp [E,F]
    positivity
  have hE1 : E ≤ 1 := by
    have hh := (hAbsorb c eps uIn hc he he16 p hp).2
    have hFE : C*E ≤ C*eps := by
      simpa only [E,F,mul_assoc] using hh
    exact (le_of_mul_le_mul_left hFE hC).trans (he16.trans (by norm_num))
  have h1norm : |h1*w| ≤ (A*C)*E := by
    have hweight : w^(-c^2-1)*w = w^(-c^2) := by
      calc
        _ = w^(-c^2-1)*w^(1 : ℝ) := by rw [Real.rpow_one]
        _ = w^(-c^2) := by rw [← Real.rpow_add hw,sub_add_cancel]
    rw [abs_mul,abs_of_pos hw]
    calc
      _ ≤ (A*eps*|uEps eps|^(c^2+2)*w^(-c^2-1))*w :=
        mul_le_mul_of_nonneg_right hh1 hw.le
      _ = A*(eps*|uEps eps|^(c^2+2)*w^(-c^2)) := by
        rw [mul_assoc _ (w^(-c^2-1)) w,hweight]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hAbsorb c eps uIn hc he he16 p hp).1 hA
        simpa only [w,E,F,mul_assoc] using h
  have h2norm : |h2*w^2| ≤ (A*C)*E := by
    have hweight : w^(-c^2-2)*w^2 = w^(-c^2) := by
      rw [← Real.rpow_natCast w 2,← Real.rpow_add hw]
      norm_num
    rw [abs_mul,abs_of_nonneg (sq_nonneg w)]
    calc
      _ ≤ (A*eps*|uEps eps|^(c^2+2)*w^(-c^2-2))*w^2 :=
        mul_le_mul_of_nonneg_right hh2 (sq_nonneg w)
      _ = A*(eps*|uEps eps|^(c^2+2)*w^(-c^2)) := by
        rw [mul_assoc _ (w^(-c^2-2)) (w^2),hweight]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (hAbsorb c eps uIn hc he he16 p hp).1 hA
        simpa only [w,E,F,mul_assoc] using h
  have hellnorm : |ell*w| ≤ B := by
    rw [abs_mul,abs_of_pos hw]
    calc
      _ ≤ B*w⁻¹*w := mul_le_mul_of_nonneg_right hell hw.le
      _ = B := by rw [mul_assoc,inv_mul_cancel₀ hw.ne',mul_one]
  have hcross : |(h1*w)*(ell*w)| ≤ (A*C)*B*E := by
    rw [abs_mul]
    calc
      _ ≤ ((A*C)*E)*B := mul_le_mul h1norm hellnorm (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hquad : (h1*w)^2 ≤ (A*C)^2*E := by
    calc
      _ = |h1*w|^2 := (sq_abs _).symm
      _ ≤ ((A*C)*E)^2 := pow_le_pow_left₀ (abs_nonneg _) h1norm 2
      _ = (A*C)^2*E^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hE1 hE)
        (sq_nonneg _)
  have hcomb : |(h2+2*h1*ell+h1^2)*w^2| ≤ K*E := by
    rw [show (h2+2*h1*ell+h1^2)*w^2 =
      h2*w^2+2*((h1*w)*(ell*w))+(h1*w)^2 by ring]
    have ht := abs_add_le (h2*w^2+2*((h1*w)*(ell*w))) ((h1*w)^2)
    have ht' := abs_add_le (h2*w^2) (2*((h1*w)*(ell*w)))
    rw [abs_of_nonneg (sq_nonneg (h1*w))] at ht
    rw [abs_mul 2 ((h1*w)*(ell*w)),abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht'
    dsimp only [K]
    nlinarith only [ht,ht',h2norm,hcross,hquad,hE]
  have hAC : A*C ≤ K := by
    dsimp [K]
    nlinarith only [mul_nonneg (mul_nonneg hA hC.le) hB,sq_nonneg (A*C)]
  constructor
  · have h := h1norm.trans (mul_le_mul_of_nonneg_right hAC hE)
    rw [abs_mul,abs_of_pos hw,← le_div_iff₀ hw] at h
    simpa only [div_eq_mul_inv,K,E,F,w,mul_assoc] using h
  · have hw2 : 0 < w^2 := by positivity
    rw [abs_mul,abs_of_pos hw2,← le_div_iff₀ hw2] at hcomb
    rw [div_eq_mul_inv,← Real.rpow_natCast w 2,← Real.rpow_neg hw.le] at hcomb
    simpa only [K,E,F,w,mul_assoc,Nat.cast_ofNat] using hcomb

/-- RR-F1-RI I-2 (RR-F1-DOWNSTREAM §2.2). The two radius terms
in the differentiated Ray equation are jointly bounded in the printed
perturbed C3 radius weight. The curve power and similarity shifts
are controlled by the original cutoff and the source parameter estimates. -/
theorem rrF1RI_crudeRadiusWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps,
      ∀ r rv rvv h1 h2 : ℝ, r ≤ |p.1| →
      |rv| ≤ B → |rvv| ≤ B*r*(|p.1|/|p.2|)^((cEps c eps)^2+1) →
      |h1| ≤ A*eps*|uEps eps|^(c^2+2)*|p.2|^(-c^2-1) →
      |h2| ≤ A*eps*|uEps eps|^(c^2+2)*|p.2|^(-c^2-2) →
      |rv*h2+rvv*h1| ≤ C*eps*|p.1|^((cEps c eps)^2+2)*|p.2|^(-(cEps c eps)^2-2) := by
  obtain ⟨Klo,hKlo,Khi,_,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let M := max 1 Klo⁻¹
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C := 64*M*(A*B+A*B*M)+1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro c eps uIn hc he he16 huIn p hp r rv rvv h1 h2 hr hrv hrvv hh1 hh2
  let x := c^2
  let y := (cEps c eps)^2
  let K := curveCoeffEps c Λ eps
  let U := |p.1|
  let W := |p.2|
  let T := |uEps eps|
  obtain ⟨hx0,hx1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hx0 hx1 he.le he16
  have hy : 0 ≤ y := sq_nonneg _
  have hyx : y ≤ x := hShift.2.2.2.2.1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hTb : uEps eps < 0 := uEps_neg he
  have hub : p.1 < 0 := hp.2.1.trans_lt hTb
  have hvb : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hub)
  have hT : 0 < T := abs_pos.mpr hTb.ne
  have hU : 0 < U := abs_pos.mpr hub.ne
  have hW : 0 < W := abs_pos.mpr hvb.ne
  have hTU : T ≤ U := by
    dsimp only [T,U]
    rw [abs_of_neg hTb,abs_of_neg hub]
    linarith only [hp.2.1]
  have hU1 : U ≤ 1 := by
    dsimp only [U]
    rw [abs_of_neg hub]
    linarith only [hp.1,huIn]
  have hCurve : K*U^(y+2) ≤ W := by
    have hv := hp.2.2.2
    rw [rrP_curveFormula hce] at hv
    simpa only [W,abs_of_neg hvb,le_neg] using hv
  have hKpower (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : K^(-d) ≤ M := by
    by_cases hK1 : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (neg_nonpos.mpr hd)).trans
        (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_ge hK (le_of_not_ge hK1)
        (show (-1 : ℝ) ≤ -d by linarith)
      rw [Real.rpow_neg_one] at hh
      exact hh.trans (((inv_le_inv₀ hK hKlo).2 (hCoeff c eps hc he.le he16).1).trans
        (le_max_right _ _))
  have hWeight : U^2*(U/W)^y ≤ M := by
    have hh := rrF1L1_curveAbsorption hU hU1 hK hy le_rfl hCurve
    have heq : U^2*(U/W)^y = U^(y+2)*W^(-y) := by
      rw [Real.div_rpow hU.le hW.le,div_eq_mul_inv,← Real.rpow_neg hW.le,
        ← mul_assoc,← Real.rpow_natCast U 2,← Real.rpow_add hU]
      congr 1
      ring
    rw [heq]
    calc
      _ ≤ K^(-y)*U^(2-y*(y+1)) := hh
      _ ≤ M*1 := mul_le_mul (hKpower y hy (hyx.trans hx1.le))
        (Real.rpow_le_one hU.le hU1 (by
          nlinarith only [mul_nonneg (show 0 ≤ 1-y from sub_nonneg.mpr (hyx.trans hx1.le))
            (show 0 ≤ y+2 by linarith)])) (by positivity) hM.le
      _ = M := mul_one _
  have hRVW : |rvv| *W ≤ B*M := by
    have hPow : (U/W)^(y+1)*W = U*(U/W)^y := by
      rw [Real.rpow_add (div_pos hU hW),Real.rpow_one]
      rw [mul_assoc,div_mul_cancel₀ _ hW.ne',mul_comm]
    calc
      _ ≤ (B*r*(U/W)^(y+1))*W := mul_le_mul_of_nonneg_right hrvv hW.le
      _ = B*r*(U*(U/W)^y) := by rw [mul_assoc _ _ W,hPow]
      _ ≤ B*(U^2*(U/W)^y) := by
        have hh := mul_le_mul_of_nonneg_left hr
          (show 0 ≤ B*(U*(U/W)^y) by positivity)
        nlinarith only [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left hWeight hB
  let d := x-y
  have hd : 0 ≤ d := sub_nonneg.mpr hyx
  have hd2 : d ≤ 2*eps := hShift.2.2.1
  have hWd : W^(-d) ≤ 64*M := by
    have hm := Real.rpow_le_rpow_of_nonpos
      (mul_pos hK (Real.rpow_pos_of_pos hU _)) hCurve (neg_nonpos.mpr hd)
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le] at hm
    have hb : (y+2)*(-d) ≥ -6*eps := by
      nlinarith only [mul_le_mul_of_nonneg_left hd2 (show 0 ≤ y+2 by linarith),
        mul_le_mul_of_nonneg_right (show y+2 ≤ 3 by linarith) he.le]
    have hUwidth := (rrP_powerWidth he hTU hU1 (-6 : ℝ)).2
    have hU6 : U^((y+2)*(-d)) ≤ 64 := by
      refine (Real.rpow_le_rpow_of_exponent_ge hU hU1 hb).trans ?_
      norm_num at hUwidth
      simpa only [neg_mul] using hUwidth
    calc
      _ ≤ _ := hm
      _ ≤ M*64 := mul_le_mul (hKpower d hd (by dsimp [d]; linarith only [hx1,hy]))
        hU6 (by positivity) hM.le
      _ = _ := mul_comm _ _
  let S := U^(y+2)*W^(-y-2)
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hH : T^(x+2)*W^(-x-2) ≤ (64*M)*S := by
    have hTy : T^(x+2) ≤ U^(y+2) :=
      (Real.rpow_le_rpow_of_exponent_ge hT (hTU.trans hU1) (by linarith)).trans
        (Real.rpow_le_rpow hT.le hTU (by positivity))
    have heq : -x-2 = (-y-2)+(-d) := by
      dsimp [d]
      ring
    rw [heq,Real.rpow_add hW]
    calc
      _ ≤ U^(y+2)*(W^(-y-2)*(64*M)) :=
        mul_le_mul hTy (mul_le_mul_of_nonneg_left hWd (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        dsimp [S]
        ring
  have hScale : |h1| ≤ (A*eps*(T^(x+2)*W^(-x-2)))*W := by
    have hEq : W^(-x-2)*W = W^(-x-1) := by
      calc
        _ = W^(-x-2)*W^(1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hW]
          congr 1
          ring
    rw [mul_assoc _ _ W,mul_assoc _ _ W,hEq]
    simpa only [T,W,x,mul_assoc] using hh1
  rw [mul_assoc (C*eps)]
  change _ ≤ C*eps*S
  calc
    _ ≤ |rv*h2|+|rvv*h1| := abs_add_le _ _
    _ ≤ B*(A*eps*(T^(x+2)*W^(-x-2)))+(B*M)*(A*eps*(T^(x+2)*W^(-x-2))) := by
      rw [abs_mul rv h2,abs_mul rvv h1]
      apply add_le_add
      · exact mul_le_mul hrv (by simpa only [T,W,x,mul_assoc] using hh2)
          (abs_nonneg _) hB
      · calc
          _ ≤ |rvv| *((A*eps*(T^(x+2)*W^(-x-2)))*W) :=
            mul_le_mul_of_nonneg_left hScale (abs_nonneg _)
          _ = (|rvv| *W)*(A*eps*(T^(x+2)*W^(-x-2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hRVW (by positivity)
    _ = (A*B+A*B*M)*eps*(T^(x+2)*W^(-x-2)) := by ring
    _ ≤ (A*B+A*B*M)*eps*((64*M)*S) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ C*eps*S := by
      dsimp only [C]
      nlinarith only [mul_nonneg he.le hS]

end CriticalCollapse.RrChainE
