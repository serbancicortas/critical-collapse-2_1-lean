module

public import CriticalCollapse.Proofs.Remainder.BondiJetScale

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: all rational Bondi conversion
errors follow from the primary double-null estimates, with the exact
weights and scalar comparison factor. Here y lists the actual values
r,rV,rVV,Ω²,φV,φVV,nφ,gammabar at a common outgoing label.
This analytic lemma does not assert supply by graph predecessors. -/
theorem bondiJetMap_from_primary {C M L : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ x t α V ε w : ℝ,
      0 < x → x ≤ 1 → 0 < t → t ≤ 1 → α ≤ 2 → V ∈ Set.Icc (0:ℝ) 1 →
      0 ≤ ε → ε ≤ w →
      let s : Fin 8 → ℝ := ![x,x*t,x*t^2,t/x,t,t^2,1/x,1]
      let a : Fin 8 → ℝ := ![x^2,x^3,x^4,x,x^2,x,x^2,x^2]
      ∀ y y' : Fin 8 → ℝ,
      (∀ i, |y i| ≤ C*s i) → (∀ i, |y' i| ≤ C*s i) →
      s 0/C ≤ y 0 → s 1/C ≤ y 1 → s 0/C ≤ y' 0 → s 1/C ≤ y' 1 →
      |y' 0-y 0| ≤ M*w*x*t →
      |y' 1-y 1| ≤ M*w*x*t →
      |y' 2-y 2| ≤ M*w*x*t^2 →
      |y' 3-y 3| ≤ M*w*t/x →
      |y' 4-(1-ε)*y 4| ≤ M*w*t →
      |y' 5-(1-ε)*y 5| ≤ M*w*t^2 →
      |y' 6-(1-ε)*y 6| ≤ M*w*x^(1-α) →
      |y' 7-y 7| ≤ M*w*(x^2+V*t) →
      (∀ j, |bondiJetMap L y' j-bondiJetMap L y j| ≤ K*w/a j) ∧
      (∀ j, |bondiJetMap L y' j-(1-ε)*bondiJetMap L y j| ≤ K*w/a j) := by
  obtain ⟨B,hB,H⟩ := bondiJetMap_weighted_differences (L := L) hC
  let D := 2*M+C
  have hD : 0 ≤ D := by dsimp [D]; linarith
  let K := B*(D+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro x t α V ε w hx hx1 ht ht1 hα hV hε hεw s a y y'
    hy hy' hyr hya hy'r hy'a hr ha hb ho hf hg hn hG
  have hw : 0 ≤ w := hε.trans hεw
  have hs (i : Fin 8) : 0 < s i := by
    fin_cases i <;> dsimp [s] <;> positivity
  let z : Fin 8 → ℝ := fun i => y i/s i
  let z' : Fin 8 → ℝ := fun i => y' i/s i
  have size (v : Fin 8 → ℝ) (hv : ∀ i, |v i| ≤ C*s i) :
      ∀ i, |v i/s i| ≤ C := by
    intro i
    rw [abs_div,abs_of_pos (hs i)]
    exact (div_le_iff₀ (hs i)).mpr (hv i)
  have pos {v : Fin 8 → ℝ} {i : Fin 8} (hv : s i/C ≤ v i) : C⁻¹ ≤ v i/s i := by
    apply (le_div_iff₀ (hs i)).mpr
    simpa only [div_eq_mul_inv,mul_comm] using hv
  have scalar {i : Fin 8} {A : ℝ}
      (hf : |y' i-(1-ε)*y i| ≤ A) : |y' i-y i| ≤ A+ε*(C*s i) := by
    have he : y' i-y i = (y' i-(1-ε)*y i)-ε*y i := by ring
    rw [he]
    calc
      _ ≤ |y' i-(1-ε)*y i|+|ε*y i| := abs_sub _ _
      _ ≤ A+ε*(C*s i) := by
        apply add_le_add hf
        rw [abs_mul,abs_of_nonneg hε]
        exact mul_le_mul_of_nonneg_left (hy i) hε
  have hMCD : M+C ≤ D := by dsimp [D]; linarith
  have hMD : M ≤ D := by dsimp [D]; linarith
  have h2MD : 2*M ≤ D := by dsimp [D]; linarith
  have herr : ∀ i, |y' i-y i| ≤ D*w*s i := by
    intro i
    fin_cases i
    · change |y' 0-y 0| ≤ D*w*x
      exact hr.trans ((mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ M*w*x)).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr hMD) (mul_nonneg hw hx.le)]))
    · change |y' 1-y 1| ≤ D*w*(x*t)
      exact ha.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hMD) (by positivity : 0 ≤ w*(x*t))])
    · change |y' 2-y 2| ≤ D*w*(x*t^2)
      exact hb.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hMD) (by positivity : 0 ≤ w*(x*t^2))])
    · change |y' 3-y 3| ≤ D*w*(t/x)
      apply ho.trans
      calc
        M*w*t/x = M*(w*(t/x)) := by ring
        _ ≤ D*(w*(t/x)) := mul_le_mul_of_nonneg_right hMD (by positivity)
        _ = _ := by ring
    · change |y' 4-y 4| ≤ D*w*t
      have Hf := scalar hf
      change |y' 4-y 4| ≤ M*w*t+ε*(C*t) at Hf
      have hew := mul_le_mul_of_nonneg_right hεw (by positivity : 0 ≤ C*t)
      have hcw := mul_le_mul_of_nonneg_right hMCD (mul_nonneg hw ht.le)
      exact Hf.trans (by nlinarith only [hew,hcw])
    · change |y' 5-y 5| ≤ D*w*t^2
      have Hg := scalar hg
      change |y' 5-y 5| ≤ M*w*t^2+ε*(C*t^2) at Hg
      have hew := mul_le_mul_of_nonneg_right hεw (by positivity : 0 ≤ C*t^2)
      have hcw := mul_le_mul_of_nonneg_right hMCD (by positivity : 0 ≤ w*t^2)
      exact Hg.trans (by nlinarith only [hew,hcw])
    · change |y' 6-y 6| ≤ D*w*(1/x)
      have Hn := scalar hn
      change |y' 6-y 6| ≤ M*w*x^(1-α)+ε*(C*(1/x)) at Hn
      have hpow : x^(1-α) ≤ 1/x := by
        rw [one_div,← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hα])
      have hpw := mul_le_mul_of_nonneg_left hpow (mul_nonneg hM hw)
      have hew := mul_le_mul_of_nonneg_right hεw (by positivity : 0 ≤ C*(1/x))
      have hcw := mul_le_mul_of_nonneg_right hMCD (by positivity : 0 ≤ w*(1/x))
      exact Hn.trans (by nlinarith only [hpw,hew,hcw])
    · change |y' 7-y 7| ≤ D*w*1
      have hx2 : x^2 ≤ 1 := by nlinarith
      have hvt : V*t ≤ 1 := by nlinarith [hV.1,hV.2]
      have hcw := mul_le_mul_of_nonneg_right h2MD hw
      have hpw := mul_le_mul_of_nonneg_left (show x^2+V*t ≤ 2 by linarith only [hx2,hvt])
        (mul_nonneg hM hw)
      exact hG.trans (by nlinarith only [hcw,hpw])
  have hdiff : ∀ i, |z' i-z i| ≤ D*w := by
    intro i
    dsimp only [z,z']
    rw [← sub_div,abs_div,abs_of_pos (hs i)]
    exact (div_le_iff₀ (hs i)).mpr (herr i)
  obtain ⟨hmetric,hscalar⟩ := H x t hx ht z z' (size y hy) (size y' hy')
    (pos hyr) (pos hya) (pos hy'r) (pos hy'a) ε w D hε hεw hD hdiff
  have hsz : (fun i => s i*z i) = y := by
    funext i
    exact mul_div_cancel₀ (y i) (hs i).ne'
  have hsz' : (fun i => s i*z' i) = y' := by
    funext i
    exact mul_div_cancel₀ (y' i) (hs i).ne'
  change (∀ j, |bondiJetMap L (fun i => s i*z' i) j-
    bondiJetMap L (fun i => s i*z i) j| ≤ B*D*w/a j) at hmetric
  change (∀ j, |bondiJetMap L (fun i => s i*z' i) j-
    (1-ε)*bondiJetMap L (fun i => s i*z i) j| ≤ B*(D+1)*w/a j) at hscalar
  rw [hsz,hsz'] at hmetric hscalar
  refine ⟨?_,hscalar⟩
  intro j
  apply (hmetric j).trans
  exact div_le_div_of_nonneg_right
    (show B*D*w ≤ K*w by dsimp [K]; nlinarith [mul_nonneg hB.le hw])
    (by fin_cases j <;> dsimp [a] <;> positivity)

end CriticalCollapse.Remainder
