module

public import CriticalCollapse.Proofs.RiiEps.SourceWidth

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-CIN (source L.2686--2689; review C5), source-chart
step: the actual cutoff |u_epsilon|=2^(-1/epsilon) converts the complete
two-sided background gamma comparison into the two-sided first-Jacobian
comparison. Its coefficient is fixed before epsilon and the incoming cone. -/
theorem source_jacobian_comparison (n : ℕ) (hn : 4 ≤ n)
    {C eps V gamma : ℝ} (hC : 1 ≤ C) (heps : 0 < eps) (heps16 : eps ≤ 1/16)
    (hV : |V| ≤ 1)
    (hgamma :
      |sourceConeCutoff eps|^((Elem.b0c n)^2) /
        (C*(|sourceConeCutoff eps|^((Elem.b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) ≤ gamma ∧
      gamma ≤ C*|sourceConeCutoff eps|^((Elem.b0c n)^2) /
        (|sourceConeCutoff eps|^((Elem.b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) :
    C⁻¹*4^(-((Elem.b0c n)^2+2)) ≤
      (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma)^(eps*(2-eps)) ∧
    (2*|sourceConeCutoff eps|^((Elem.b0c n)^2)/gamma)^(eps*(2-eps)) ≤ 4*C := by
  let U := |sourceConeCutoff eps|
  let a := (Elem.b0c n)^2
  let h := a+2
  let s := eps*(2-eps)
  let D := U^h+|V|^(2*(n : ℝ)-1)
  let B := 2*U^a/gamma
  have hC0 : 0 < C := by linarith
  have hh : 0 < h := by dsimp [h,a]; positivity
  have hs : 0 < s := by dsimp [s]; exact mul_pos heps (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg (1-eps)]
  have hUeq : U = (2 : ℝ)^(-(1/eps)) := by
    dsimp [U,sourceConeCutoff]
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  have hU : 0 < U := by rw [hUeq]; positivity
  have hU1 : U ≤ 1 := by
    rw [hUeq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hD : 0 < D := by dsimp [D]; positivity
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ 2*(n : ℝ)-1 := by linarith
  have hD2 : D ≤ 2 := by
    have h1 := Real.rpow_le_one hU.le hU1 hh.le
    have h2 := Real.rpow_le_one (abs_nonneg V) hV hq
    dsimp [D]
    linarith
  change U^a/(C*D) ≤ gamma ∧ gamma ≤ C*U^a/D at hgamma
  have hg : 0 < gamma := (div_pos (by positivity) (mul_pos hC0 hD)).trans_le hgamma.1
  have hupper := (le_div_iff₀ hD).mp hgamma.2
  have hlower := (div_le_iff₀ (mul_pos hC0 hD)).mp hgamma.1
  have hBlow : U^h/C ≤ B := by
    apply (le_div_iff₀ hg).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hC0).mpr
    have hUD : U^h ≤ D := by dsimp [D]; exact le_add_of_nonneg_right (by positivity)
    have hm := mul_le_mul_of_nonneg_right hUD hg.le
    nlinarith [Real.rpow_pos_of_pos hU a]
  have hBup : B ≤ 4*C := by
    have hhB : B ≤ 2*C*D := by
      apply (div_le_iff₀ hg).mpr
      nlinarith
    exact hhB.trans (by nlinarith)
  have hpow : (U^h)^s = (2 : ℝ)^(-h*(2-eps)) := by
    rw [hUeq,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp [s]
    field_simp
  have hcut : (4 : ℝ)^(-h) ≤ (U^h)^s := by
    rw [hpow,show (4 : ℝ) = 2^(2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hClow : C⁻¹ ≤ (C⁻¹)^s := by
    have hinv : 0 < C⁻¹ := inv_pos.mpr hC0
    have hinv1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hinv hinv1 hs1
  have hBlo : C⁻¹*4^(-h) ≤ B^s := by
    calc
      _ ≤ (C⁻¹)^s*(U^h)^s := mul_le_mul hClow hcut (by positivity) (by positivity)
      _ = (U^h/C)^s := by rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ B^s := Real.rpow_le_rpow (by positivity) hBlow hs.le
  refine ⟨hBlo,?_⟩
  calc
    B^s ≤ (4*C)^s := Real.rpow_le_rpow (by dsimp [B]; positivity) hBup hs.le
    _ ≤ (4*C)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
    _ = 4*C := Real.rpow_one _

/-- Graph node RIIE2-CIN (source L.2686--2689; review C5), source width
step: the complete two-sided source gamma comparison yields negativity,
quadratic width and the square-root width estimate for the actual integral
defining the renormalized endpoint. The finite epsilon minimum is explicit
and chosen before the gamma trace or any incoming cone. -/
theorem source_width_of_gamma (n : ℕ) (hn : 4 ≤ n)
    {L C : ℝ} (hL : L < 0) (hC : 1 ≤ C) :
    let k := Real.log 2/(n : ℝ)
    let M := max 1 (|L|^2)
    let eps0 := min (min (1/16 : ℝ) (k^3/(27*(4*C*M+1)))) (k^3/(27*(M+1)))
    0 < eps0 ∧ eps0 ≤ 1/16 ∧
    ∀ (eps : ℝ) (gamma : ℝ → ℝ), 0 < eps → eps ≤ eps0 →
      ContinuousOn gamma (Icc (sourceStripEndpoint n L eps) 0) →
      (∀ V ∈ Icc (sourceStripEndpoint n L eps) 0,
        |sourceConeCutoff eps|^((Elem.b0c n)^2) /
          (C*(|sourceConeCutoff eps|^((Elem.b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) ≤ gamma V ∧
        gamma V ≤ C*|sourceConeCutoff eps|^((Elem.b0c n)^2) /
          (|sourceConeCutoff eps|^((Elem.b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) →
      sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps) < 0 ∧
      |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)| ≤ eps^2 ∧
      |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)|^((1 : ℝ)/2) ≤ eps := by
  dsimp only
  let k := Real.log 2/(n : ℝ)
  let M := max 1 (|L|^2)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 0 < k := div_pos (Real.log_pos (by norm_num)) hn0
  have hM : 0 ≤ M := (zero_le_one.trans (le_max_left _ _))
  obtain ⟨hcut,hwidth⟩ := source_width_cutoff n hn hL hC
  refine ⟨lt_min hcut (by positivity), (min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro eps gamma heps heps0 hcontinuous hgamma
  have hepsCut := heps0.trans (min_le_left _ _)
  have heps16 : eps ≤ 1/16 := hepsCut.trans (min_le_left _ _)
  have heps1 : eps ≤ 1 := by linarith
  have hepsExp := heps0.trans (min_le_right _ _)
  have hV := source_strip_endpoint_bound n hn hL heps heps16
  have hV2 := (exponential_half_width hM hk heps hepsExp hV.2).1
  have hV1 : |sourceStripEndpoint n L eps| ≤ 1 := hV2.trans (by nlinarith)
  apply hwidth eps gamma heps hepsCut hcontinuous
  intro V hVI
  have hVabs : |V| ≤ 1 := by
    rw [abs_of_nonpos hVI.2]
    rw [abs_of_neg hV.1] at hV1
    linarith [hVI.1]
  exact source_jacobian_comparison n hn hC heps heps16 hVabs (hgamma V hVI)

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (source L.2304; review C5),
choice-order step: a positive epsilon cutoff is chosen after the fixed cone
so that the actual future matching cone lies strictly to its future. The
cutoff is explicit and independent of all epsilon-dependent fields. -/
theorem source_cutoff_after_cone {uIn : ℝ} (huIn : uIn < 0) :
    let eps0 := Real.log 2/(|Real.log (-uIn)|+1)
    0 < eps0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ eps0 →
      uIn < sourceConeCutoff eps ∧ sourceConeCutoff eps < 0 := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < |Real.log (-uIn)|+1 := by positivity
  refine ⟨div_pos hlog2 hden,?_⟩
  intro eps heps heps0
  have hscale : |Real.log (-uIn)|+1 ≤ Real.log 2/eps := by
    apply (le_div_iff₀ heps).mpr
    have hh := (le_div_iff₀ hden).mp heps0
    nlinarith
  have hexp : -(Real.log 2/eps) < Real.log (-uIn) := by
    linarith [neg_abs_le (Real.log (-uIn))]
  have hsmall : (2 : ℝ)^(-(1/eps)) < -uIn := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log 2 * (-(1/eps)) = -(Real.log 2/eps) := by ring
    rw [he,← Real.exp_log (by linarith : 0 < -uIn)]
    exact Real.exp_lt_exp.mpr hexp
  constructor
  · dsimp [sourceConeCutoff]
    linarith
  · dsimp [sourceConeCutoff]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)

end CriticalCollapse.RiiEps
