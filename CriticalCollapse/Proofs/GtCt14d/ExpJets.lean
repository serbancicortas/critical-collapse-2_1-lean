module

public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.356): exponentials of numbers of absolute value at most
one half are bounded by two, and their difference is bounded by twice the input difference. -/
theorem exp_small_comparison {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |Real.exp x| ≤ 2 ∧ |Real.exp x - Real.exp y| ≤ 2 * |x - y| := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hh := exp_le_one_add_two_abs (x := 1 / 2) le_rfl
    norm_num at hh ⊢
    exact hh
  have hx' : Real.exp x ≤ 2 := (Real.exp_le_exp.mpr ((le_abs_self x).trans hx)).trans he
  exact ⟨by rwa [abs_of_pos (Real.exp_pos x)],
    (Goursat.abs_exp_sub_exp_le hx hy).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

/-- Graph node GT-CT-14 (proof L.356–359): first jets of a small lapse exponential. -/
theorem jetBound_exp_one {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (cf : ContDiffOn ℝ 2 f D)
    (bf : JetDist 2 D f (fun _ => 0) M) (hf : ∀ p ∈ D, |f p| ≤ 1 / 2) :
    JetDist 1 D (fun q => Real.exp (f q)) (fun _ => 0) (2 * (M + 1)) := by
  apply jetBound_one
  · intro p hp
    have hh := (exp_small_comparison (hf p hp) (hf p hp)).1
    linarith
  · intro p hp d
    rw [pd_exp hu (cf.differentiableOn two_ne_zero) d hp, abs_mul]
    have bdf : |pd D d f p| ≤ M := by simpa using (bf.pd_zero d).zero p hp
    have hh := mul_le_mul (exp_small_comparison (hf p hp) (hf p hp)).1 bdf
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith

/-- Graph node GT-CT-14 (proof L.356–359): exponentiation is Lipschitz on first jets
when the values lie in the half-unit interval. -/
theorem jetDist_exp_one {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (cf : ContDiffOn ℝ 2 f D) (cg : ContDiffOn ℝ 2 g D)
    (bg : JetDist 2 D g (fun _ => 0) M) (h : JetDist 2 D f g ε)
    (hf : ∀ p ∈ D, |f p| ≤ 1 / 2) (hg : ∀ p ∈ D, |g p| ≤ 1 / 2) :
    JetDist 1 D (fun q => Real.exp (f q)) (fun q => Real.exp (g q)) (2 * (M + 1) * ε) := by
  have bv : ∀ p ∈ D, |Real.exp (f p) - Real.exp (g p)| ≤ 2 * ε := fun p hp =>
    (exp_small_comparison (hf p hp) (hg p hp)).2.trans
      (mul_le_mul_of_nonneg_left (h.zero p hp) (by norm_num))
  have bd : ∀ d : Bool, JetDist 0 D (pd D d (fun q => Real.exp (f q)))
      (pd D d (fun q => Real.exp (g q))) (2 * (M + 1) * ε) := by
    intro d p hp
    rw [pd_exp hu (cf.differentiableOn two_ne_zero) d hp,
      pd_exp hu (cg.differentiableOn two_ne_zero) d hp]
    have hh := abs_mul_sub_mul_bound
      (exp_small_comparison (hf p hp) (hg p hp)).1
      (show |pd D d g p| ≤ M by simpa using (bg.pd_zero d).zero p hp)
      (bv p hp) ((h.pd d).zero p hp)
    nlinarith
  exact ⟨fun p hp => (bv p hp).trans (by nlinarith), bd true, bd false⟩

/-- Graph node GT-CT-14 (proof L.356–359): exponentiation is uniformly bounded and
Lipschitz through order two, with constant `4(M+1)²`. -/
theorem jetDist_exp_two {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (cf : ContDiffOn ℝ 2 f D) (cg : ContDiffOn ℝ 2 g D)
    (bf : JetDist 2 D f (fun _ => 0) M) (bg : JetDist 2 D g (fun _ => 0) M)
    (h : JetDist 2 D f g ε) (hf : ∀ p ∈ D, |f p| ≤ 1 / 2) (hg : ∀ p ∈ D, |g p| ≤ 1 / 2) :
    JetDist 2 D (fun q => Real.exp (f q)) (fun q => Real.exp (g q)) (4 * (M + 1) ^ 2 * ε) := by
  have e1 := jetDist_exp_one hu hM hε cf cg bg h hf hg
  have b1 := jetBound_exp_one hu hM cf bf hf
  have he1 : 0 ≤ 2 * (M + 1) * ε := by positivity
  have bd : ∀ d : Bool, JetDist 1 D (pd D d (fun q => Real.exp (f q)))
      (pd D d (fun q => Real.exp (g q))) (4 * (M + 1) ^ 2 * ε) := by
    intro d
    have hh := jetDist_mul hu he1 hε (cf.exp.of_le (by norm_num)) (cg.exp.of_le (by norm_num))
      (pd_contDiffOn hu cf d) (pd_contDiffOn hu cg d) b1 (bg.pd_zero d) e1 (h.pd d)
    have hh' := hh.congr
      (fun p hp => (pd_exp hu (cf.differentiableOn two_ne_zero) d hp).symm)
      (fun p hp => (pd_exp hu (cg.differentiableOn two_ne_zero) d hp).symm)
    convert hh' using 1; ring
  refine ⟨?_, bd true, bd false⟩
  intro p hp
  have hh := e1.zero p hp
  have hm : 2 * (M + 1) ≤ 4 * (M + 1) ^ 2 := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_right hm hε)

/-- Graph node GT-CT-14 (proof L.356–359): uniform second-jet bound on a small lapse exponential. -/
theorem jetBound_exp_two {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (cf : ContDiffOn ℝ 2 f D)
    (bf : JetDist 2 D f (fun _ => 0) M) (hf : ∀ p ∈ D, |f p| ≤ 1 / 2) :
    JetDist 2 D (fun q => Real.exp (f q)) (fun _ => 0) (4 * (M + 1) ^ 2) := by
  have b1 := jetBound_exp_one hu hM cf bf hf
  have bd : ∀ d : Bool, JetDist 1 D (pd D d (fun q => Real.exp (f q)))
      (fun _ => 0) (4 * (M + 1) ^ 2) := by
    intro d
    have hh := jetBound_mul hu (by positivity : 0 ≤ 2 * (M + 1)) hM
      (cf.exp.of_le (by norm_num)) (pd_contDiffOn hu cf d) b1 (bf.pd_zero d)
    have hh' := hh.congr
      (fun p hp => (pd_exp hu (cf.differentiableOn two_ne_zero) d hp).symm) (fun _ _ => rfl)
    exact hh'.mono (by norm_num; nlinarith)
  rw [jetDist_zero_succ]
  exact ⟨fun p hp => ((exp_small_comparison (hf p hp) (hf p hp)).1).trans (by nlinarith),
    bd true, bd false⟩

end CriticalCollapse.GtCt14
