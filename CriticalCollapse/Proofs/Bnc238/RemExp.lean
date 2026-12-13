module

public import CriticalCollapse.Proofs.Bnc238.LinOp

/-!
# BNC09-00#corrector, step 3: second-order Taylor jets of the exponential

`T = e^{f} − e^{g} − e^{g}(f − g)` is quadratically small in the `C²` jets of `f − g`,
uniformly for `|f|, |g| ≤ ½` with `C²` jets bounded by `M`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14

/-- The constant of the exponential Taylor jet bound. -/
def expTaylorConstant (M : ℝ) : ℝ := 8 * (M + 1) ^ 2

theorem exp_taylor_abs {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |Real.exp x - Real.exp y - Real.exp y * (x - y)| ≤ 2 * (x - y) ^ 2 := by
  have hxy : |x - y| ≤ 1 := (abs_sub _ _).trans (by linarith)
  have h1 := Real.abs_exp_sub_one_sub_id_le hxy
  have hey : |Real.exp y| ≤ 2 := (exp_small_comparison hy hx).1
  have e : Real.exp x - Real.exp y - Real.exp y * (x - y) =
      Real.exp y * (Real.exp (x - y) - 1 - (x - y)) := by
    rw [show Real.exp x = Real.exp y * Real.exp (x - y) by rw [← Real.exp_add]; ring_nf]
    ring
  rw [e, abs_mul]
  calc |Real.exp y| * |Real.exp (x - y) - 1 - (x - y)| ≤ 2 * (x - y) ^ 2 :=
        mul_le_mul hey h1 (abs_nonneg _) (by norm_num)

/-- Graph node BNC09-00#corrector (the exponential factor of the quadratic
remainder): for `f, g ∈ C²(D)` with `C²` jets bounded by `M`, `|f|, |g| ≤ ½` and
`‖f − g‖_{C²} ≤ ε`, `‖e^{f} − e^{g} − e^{g}(f − g)‖_{C²} ≤ 8(M+1)² ε²`. -/
theorem expTaylor_jets {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {M ε : ℝ} (hM : 0 ≤ M)
    (hε : 0 ≤ ε) {f g : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f D) (cg : ContDiffOn ℝ 2 g D)
    (bf : JetDist 2 D f (fun _ => 0) M) (bg : JetDist 2 D g (fun _ => 0) M)
    (h : JetDist 2 D f g ε) (hf : ∀ p ∈ D, |f p| ≤ 1 / 2) (hg : ∀ p ∈ D, |g p| ≤ 1 / 2) :
    JetDist 2 D (fun q => Real.exp (f q) - Real.exp (g q) - Real.exp (g q) * (f q - g q))
      (fun _ => 0) (expTaylorConstant M * ε ^ 2) := by
  set T : ℝ × ℝ → ℝ := fun q => Real.exp (f q) - Real.exp (g q) - Real.exp (g q) * (f q - g q)
    with hT
  have df : DifferentiableOn ℝ f D := cf.differentiableOn (by norm_num)
  have dg : DifferentiableOn ℝ g D := cg.differentiableOn (by norm_num)
  have cf1 : ContDiffOn ℝ 1 f D := cf.of_le (by norm_num)
  have cg1 : ContDiffOn ℝ 1 g D := cg.of_le (by norm_num)
  have cT : ContDiffOn ℝ 1 T D := (cf1.exp.sub cg1.exp).sub (cg1.exp.mul (cf1.sub cg1))
  -- the derivative identity `∂T = T ∂f + e^g (f − g)(∂f − ∂g)`
  have hd : ∀ d, EqOn (pd D d T)
      (fun q => T q * pd D d f q + Real.exp (g q) * (f q - g q) * (pd D d f q - pd D d g q)) D := by
    intro d p hp
    have e1 := pd_sub (f := fun q => Real.exp (f q) - Real.exp (g q))
      (g := fun q => Real.exp (g q) * (f q - g q)) hu d (df.exp.sub dg.exp)
      (dg.exp.mul (df.sub dg)) hp
    have e2 := pd_sub (f := fun q => Real.exp (f q)) (g := fun q => Real.exp (g q)) hu d
      df.exp dg.exp hp
    have e3 := pd_mul (f := fun q => Real.exp (g q)) (g := fun q => f q - g q) hu dg.exp
      (df.sub dg) d hp
    have e4 := pd_sub hu d df dg hp
    have e5 := pd_exp hu df d hp
    have e6 := pd_exp hu dg d hp
    simp only at e1 e2 e3 e4
    rw [show pd D d T p = _ from e1, e2, e3, e4, e5, e6]
    simp only [hT]
    ring
  -- pointwise bounds
  have hdif : ∀ p ∈ D, |f p - g p| ≤ ε := fun p hp => h.zero p hp
  have hT0 : ∀ p ∈ D, |T p| ≤ 2 * ε ^ 2 := fun p hp => by
    have := exp_taylor_abs (hf p hp) (hg p hp)
    refine this.trans ?_
    have := sq_le_sq' (abs_le.1 (hdif p hp)).1 (abs_le.1 (hdif p hp)).2
    nlinarith
  have bf1 : ∀ p ∈ D, ∀ d, |pd D d f p| ≤ M := fun p hp d => by
    simpa only [sub_zero] using (bf.pd_zero d).zero p hp
  have hdd : ∀ p ∈ D, ∀ d, |pd D d f p - pd D d g p| ≤ ε := fun p hp d =>
    (h.pd d).zero p hp
  have heg : ∀ p ∈ D, |Real.exp (g p)| ≤ 2 := fun p hp => (exp_small_comparison (hg p hp) (hf p hp)).1
  have hT1 : JetDist 1 D T (fun _ => 0) ((2 * M + 2) * ε ^ 2) := by
    apply jetBound_one
    · intro p hp
      refine (hT0 p hp).trans ?_
      nlinarith [sq_nonneg ε]
    · intro p hp d
      rw [hd d hp]
      calc |T p * pd D d f p + Real.exp (g p) * (f p - g p) * (pd D d f p - pd D d g p)|
          ≤ |T p| * |pd D d f p| + |Real.exp (g p)| * |f p - g p| * |pd D d f p - pd D d g p| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ (2 * ε ^ 2) * M + 2 * ε * ε := by
            gcongr
            · exact hT0 p hp
            · exact bf1 p hp d
            · exact heg p hp
            · exact hdif p hp
            · exact hdd p hp d
        _ = (2 * M + 2) * ε ^ 2 := by ring
  -- second order
  have be := jetBound_exp_one hu hM cg bg hg
  have dfg : JetDist 1 D (fun q => f q - g q) (fun _ => 0) ε := jetDist_sub hu cf1 cg1 h.lower
  have cpf := fun d => pd_contDiffOn hu (n := 1) cf d
  have cpg := fun d => pd_contDiffOn hu (n := 1) cg d
  have dpd : ∀ d, JetDist 1 D (fun q => pd D d f q - pd D d g q) (fun _ => 0) ε := fun d =>
    jetDist_sub hu (cpf d) (cpg d) (h.pd d)
  have hpart : ∀ d, JetDist 1 D (pd D d T) (fun _ => 0)
      (2 ^ 1 * ((2 * M + 2) * ε ^ 2) * M + 2 ^ 1 * (2 ^ 1 * (2 * (M + 1)) * ε) * ε) := by
    intro d
    have m1 := jetBound_mul hu (by positivity) hM cT (cpf d) hT1 (bf.pd_zero d)
    have m2 := jetBound_mul hu (by positivity) hε cg1.exp (cf1.sub cg1) be dfg
    have m3 := jetBound_mul hu (by positivity) hε (cg1.exp.mul (cf1.sub cg1))
      ((cpf d).sub (cpg d)) m2 (dpd d)
    have s := jb_add hu (cT.mul (cpf d)) ((cg1.exp.mul (cf1.sub cg1)).mul ((cpf d).sub (cpg d)))
      m1 m3
    exact s.congr (fun q hq => (hd d hq).symm) (fun _ _ => rfl)
  rw [jetDist_zero_succ]
  have hK : 2 ^ 1 * ((2 * M + 2) * ε ^ 2) * M + 2 ^ 1 * (2 ^ 1 * (2 * (M + 1)) * ε) * ε ≤
      expTaylorConstant M * ε ^ 2 := by
    unfold expTaylorConstant; nlinarith [sq_nonneg ε, mul_nonneg hM (sq_nonneg ε)]
  refine ⟨fun p hp => ?_, (hpart true).mono hK, (hpart false).mono hK⟩
  refine (hT0 p hp).trans ?_
  have h1 : 1 ≤ (M + 1) ^ 2 := by nlinarith
  unfold expTaylorConstant
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)]

end CriticalCollapse.Bnc238
