module

public import CriticalCollapse.Proofs.BpChainB.LocalGronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC#gronwall-linearisation,:
one rectangle constant suffices for both integral inequalities and both final
bounds. The final constant is chosen after the original Gronwall coefficient,
so enlarging it to close the X bound does not create a circular estimate. -/
theorem linearised_system_bounds (p : ℕ) {A B E0 sigma lam : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E0) (hsigma : 0 ≤ sigma)
    {X Z : ℝ → ℝ} (hX : ContinuousOn X (Icc 0 sigma))
    (hZ : ContinuousOn Z (Icc 0 sigma)) (hZ0 : ∀ v ∈ Icc 0 sigma, 0 ≤ Z v)
    (hXin : ∀ v ∈ Icc 0 sigma, X v ≤ A * (|lam| * v ^ p + Z v))
    (hZout : ∀ v ∈ Icc 0 sigma, Z v ≤ B * ∫ t in (0 : ℝ)..v, (X t + Z t)) :
    ∃ C : ℝ, 0 < C ∧ E0 ≤ C ∧ ∀ v ∈ Icc 0 sigma,
      X v ≤ C * (|lam| * v ^ p + Z v) ∧
      Z v ≤ C * ∫ t in (0 : ℝ)..v, (|lam| * t ^ p + Z t) ∧
      Z v ≤ C * |lam| * v ^ (p+1) * Real.exp (C*v) / (p+1) ∧
      X v ≤ C * |lam| * v ^ p := by
  let K := B * (A+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF : ∀ v ∈ Icc 0 sigma, 0 ≤ |lam| * v ^ p := fun v hv => mul_nonneg (abs_nonneg _) (pow_nonneg hv.1 _)
  have hFc : ContinuousOn (fun v : ℝ => |lam| * v ^ p) (Icc 0 sigma) := by fun_prop
  have hVol : ∀ v ∈ Icc 0 sigma,
      Z v ≤ K * ∫ t in (0 : ℝ)..v, (|lam| * t ^ p + Z t) := by
    intro v hv
    have hsub : Icc 0 v ⊆ Icc 0 sigma := Icc_subset_Icc_right hv.2
    have hi := intervalIntegral.integral_mono_on hv.1
      (((hX.add hZ).mono hsub).intervalIntegrable_of_Icc (μ := volume) hv.1)
      ((((hFc.add hZ).const_mul (A+1)).mono hsub).intervalIntegrable_of_Icc (μ := volume) hv.1)
      (fun t ht => show X t+Z t ≤ (A+1)*(|lam| *t^p+Z t) by
        linarith only [hXin t (hsub ht),hF t (hsub ht)])
    rw [intervalIntegral.integral_const_mul] at hi
    exact (hZout v hv).trans (by
      have hh := mul_le_mul_of_nonneg_left hi hB
      simpa only [K,mul_assoc,Pi.add_apply] using hh)
  have hZG := bpPertLoc_gronwall_step p hK hZ hVol
  have hrough : ∀ v ∈ Icc 0 sigma,
      Z v ≤ (K*sigma*Real.exp (K*sigma)) * (|lam| *v^p) := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    have hden : (1 : ℝ) ≤ p+1 := by linarith only [Nat.cast_nonneg (α := ℝ) p]
    have hd := div_le_self (show 0 ≤ K*|lam| *v^(p+1)*Real.exp (K*v) by positivity) hden
    have he : Real.exp (K*v) ≤ Real.exp (K*sigma) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hK)
    have hm := mul_le_mul hv.2 he (Real.exp_pos _).le hsigma
    have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hK (hF v hv))
    have hp : v^(p+1) = v^p*v := pow_succ _ _
    calc
      Z v ≤ K*|lam| *v^(p+1)*Real.exp (K*v)/(p+1) := hZG v hv
      _ ≤ K*|lam| *v^(p+1)*Real.exp (K*v) := hd
      _ ≤ _ := by rw [hp]; nlinarith only [hm']
  let D := A * (1+K*sigma*Real.exp (K*sigma))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hXfinal : ∀ v ∈ Icc 0 sigma, X v ≤ D*(|lam| *v^p) := by
    intro v hv
    have hh := mul_le_mul_of_nonneg_left (hrough v hv) hA
    dsimp only [D]
    nlinarith only [hXin v hv,hh]
  let C := 1+E0+A+K+D
  have hC : 0 < C := by dsimp [C]; positivity
  have hCE : E0 ≤ C := by dsimp [C]; linarith
  have hCA : A ≤ C := by dsimp [C]; linarith
  have hCK : K ≤ C := by dsimp [C]; linarith
  have hCD : D ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,hCE,?_⟩
  intro v hv
  have hv0 : 0 ≤ v := hv.1
  have hJ : 0 ≤ ∫ t in (0 : ℝ)..v, (|lam| *t^p+Z t) :=
    intervalIntegral.integral_nonneg hv.1 (fun t ht =>
      add_nonneg (hF t ⟨ht.1,ht.2.trans hv.2⟩) (hZ0 t ⟨ht.1,ht.2.trans hv.2⟩))
  refine ⟨(hXin v hv).trans (mul_le_mul_of_nonneg_right hCA (add_nonneg (hF v hv) (hZ0 v hv))),
    (hVol v hv).trans (mul_le_mul_of_nonneg_right hCK hJ),?_,?_⟩
  · apply (hZG v hv).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : Real.exp (K*v) ≤ Real.exp (C*v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCK hv.1)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK (abs_nonneg lam)) (pow_nonneg hv.1 _)) he
      (Real.exp_pos _).le (by positivity)
  · exact (hXfinal v hv).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCD (hF v hv))

end CriticalCollapse.BpChainB
