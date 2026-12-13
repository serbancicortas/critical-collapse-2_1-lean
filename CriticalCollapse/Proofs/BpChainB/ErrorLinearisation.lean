module

public import CriticalCollapse.Proofs.BpChainB.LocalMaxima

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Model2

/-- BP-PERT-LOC#gronwall-linearisation,:
the reciprocal-radius difference is Lipschitz on a positive-radius rectangle. -/
theorem reciprocal_radius_difference {rho rl r0 A B : ℝ}
    (hrho : 0 < rho) (hrl : rho ≤ rl) (hr0 : rho ≤ r0) :
    |A / rl - B / r0| ≤ |A - B| / rho + |rl - r0| * |B| / rho ^ 2 := by
  have hl : 0 < rl := hrho.trans_le hrl
  have h0 : 0 < r0 := hrho.trans_le hr0
  have he : A / rl - B / r0 = (A - B) / rl - (rl - r0) * B / (rl * r0) := by
    field_simp; ring
  rw [he]
  calc
    _ ≤ |(A - B) / rl| + |(rl - r0) * B / (rl * r0)| := abs_sub _ _
    _ = |A - B| / rl + |rl - r0| * |B| / (rl * r0) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hl, abs_of_pos (mul_pos hl h0)]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hrho hrl)
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hrho)
        (by simpa only [pow_two] using mul_le_mul hrl hr0 hrho.le hl.le))

/-- BP-PERT-LOC#gronwall-linearisation, L.604: direct estimate of the source
Err by the four differences in Z. Only bounded background factors and positive
radius minima are used, as required in the source local rectangle argument. -/
theorem perturbationError_linear_bound {L rho B r0 rl g0 gl theta0 du0 dul dur : ℝ}
    (hrho : 0 < rho) (hrl : rho ≤ rl) (hr0 : rho ≤ r0)
    (hB : 0 ≤ B) (hgl : |gl| ≤ B) (hr0B : |r0| ≤ B)
    (htheta : |theta0| ≤ B) (hphi : |Real.sqrt r0 * du0| ≤ B) :
    |(L / 2) * (rl * gl - r0 * g0) * theta0 -
        (1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0)| ≤
      (|L| / 2 * B ^ 2 + 1 / (2 * rho) + B / (2 * rho ^ 2)) *
        (|rl - r0| + |gl - g0| + |dur| + |Real.sqrt rl * dul - Real.sqrt r0 * du0|) := by
  have hl : 0 < rl := hrho.trans_le hrl
  have h0 : 0 < r0 := hrho.trans_le hr0
  have hsL : Real.sqrt rl ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have hs0 : Real.sqrt r0 ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hlid : (Real.sqrt rl)⁻¹ * dul = (Real.sqrt rl * dul) / rl := by
    calc
      _ = (Real.sqrt rl * dul) / Real.sqrt rl ^ 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt hl.le]
  have h0id : (Real.sqrt r0)⁻¹ * du0 = (Real.sqrt r0 * du0) / r0 := by
    calc
      _ = (Real.sqrt r0 * du0) / Real.sqrt r0 ^ 2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt h0.le]
  have hconvert : (Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0 =
      (Real.sqrt rl * dul) / rl - (Real.sqrt r0 * du0) / r0 := by rw [hlid,h0id]
  have hp := reciprocal_radius_difference (A := Real.sqrt rl * dul) (B := Real.sqrt r0 * du0) hrho hrl hr0
  have hg : |rl * gl - r0 * g0| ≤ B * (|rl - r0| + |gl - g0|) := by
    calc
      _ = |(rl - r0) * gl + r0 * (gl - g0)| := by congr 1; ring
      _ ≤ |(rl - r0) * gl| + |r0 * (gl - g0)| := abs_add_le _ _
      _ ≤ |rl - r0| * B + B * |gl - g0| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hgl (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hr0B (abs_nonneg _))
      _ = _ := by ring
  have hfirst : |(L / 2) * (rl * gl - r0 * g0) * theta0| ≤
      (|L| / 2 * B ^ 2) * (|rl - r0| + |gl - g0|) := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hg (show 0 ≤ |L| / 2 by positivity)) htheta
      (abs_nonneg _) (by positivity : 0 ≤ |L| / 2 * (B * (|rl - r0| + |gl - g0|)))
    nlinarith only [hh]
  have hsecond : |(1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0)| ≤
      (1 / (2 * rho)) * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
      (B / (2 * rho ^ 2)) * |rl - r0| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),hconvert]
    have hpb := mul_le_mul_of_nonneg_left hphi (abs_nonneg (rl-r0))
    have hpd := div_le_div_of_nonneg_right hpb (sq_nonneg rho)
    have hh := mul_le_mul_of_nonneg_left (hp.trans (add_le_add le_rfl hpd)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      _ ≤ _ := hh
      _ = _ := by ring
  let S := |rl - r0| + |gl - g0| + |dur| + |Real.sqrt rl * dul - Real.sqrt r0 * du0|
  have hSrg : |rl - r0| + |gl - g0| ≤ S := by
    dsimp [S]
    linarith only [abs_nonneg (rl-r0), abs_nonneg (gl-g0), abs_nonneg dur,
      abs_nonneg (Real.sqrt rl * dul - Real.sqrt r0 * du0)]
  have hSp : |Real.sqrt rl * dul - Real.sqrt r0 * du0| ≤ S := by
    dsimp [S]
    linarith only [abs_nonneg (rl-r0), abs_nonneg (gl-g0), abs_nonneg dur,
      abs_nonneg (Real.sqrt rl * dul - Real.sqrt r0 * du0)]
  have hSr : |rl - r0| ≤ S := by
    dsimp [S]
    linarith only [abs_nonneg (rl-r0), abs_nonneg (gl-g0), abs_nonneg dur,
      abs_nonneg (Real.sqrt rl * dul - Real.sqrt r0 * du0)]
  have h1 := mul_le_mul_of_nonneg_left hSrg (show 0 ≤ |L| / 2 * B ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hSp (show 0 ≤ 1 / (2 * rho) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hSr (show 0 ≤ B / (2 * rho ^ 2) by positivity)
  have ht := abs_sub ((L / 2) * (rl * gl - r0 * g0) * theta0)
    ((1 / 2 : ℝ) * ((Real.sqrt rl)⁻¹ * dul - (Real.sqrt r0)⁻¹ * du0))
  calc
    _ ≤ _ := ht
    _ ≤ (|L| / 2 * B ^ 2) * (|rl - r0| + |gl - g0|) +
        ((1 / (2 * rho)) * |Real.sqrt rl * dul - Real.sqrt r0 * du0| +
          (B / (2 * rho ^ 2)) * |rl - r0|) := add_le_add hfirst hsecond
    _ ≤ (|L| / 2 * B ^ 2) * S + ((1 / (2 * rho)) * S + (B / (2 * rho ^ 2)) * S) :=
      add_le_add h1 (add_le_add h2 h3)
    _ = _ := by dsimp [S]; ring

/-- BP-PERT-LOC#gronwall-linearisation,:
on the actual source rectangle there is one finite positive C_K such that
|Err|<=C_K Z. The constant is chosen once from the compact field bounds. -/
theorem bpPertLoc_error_linearisation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 uTop sigma rho : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ uTop) (hsigma : 0 ≤ sigma) (hrho : 0 < rho)
    (hKD : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ D)
    (hKE : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ E)
    (hrvl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, partialV D rl q ≠ 0)
    (hrv0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, partialV E r0 q ≠ 0)
    (hrl : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, rho ≤ rl q)
    (hr0 : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, rho ≤ r0 q) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma,
      |perturbationError L E D O0 r0 phi0 Ol rl phil q| ≤
        C * localZ u0 uTop E D O0 r0 phi0 Ol rl phil q.2 := by
  let K := Icc u0 uTop ×ˢ Icc 0 sigma
  let H := fun q : ℝ × ℝ => |renormLapse D Ol rl q| + |r0 q| +
    |renormDvPhi E r0 phi0 q| + |Real.sqrt (r0 q) * partialU E phi0 q|
  have hHC : ContinuousOn H K := (((gamma_continuousOn hl hKD hrvl).abs.add
    (hb.2.2.2.1.continuousOn.mono hKE).abs).add (theta_continuousOn hb hKE hrv0).abs).add
      (((hb.2.2.2.1.continuousOn.mono hKE).sqrt.mul
        ((DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.mono hKE)).abs)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hHC
  have hBq : ∀ q ∈ K, H q ≤ B := fun q hq => hB (mem_image_of_mem _ hq)
  have hB0 : 0 ≤ B := by
    have hh := hBq (u0,0) ⟨⟨le_rfl,hu⟩,le_rfl,hsigma⟩
    have hnon : 0 ≤ H (u0,0) := by dsimp [H]; positivity
    exact hnon.trans hh
  let C := |L| / 2 * B ^ 2 + 1 / (2 * rho) + B / (2 * rho ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro q hq
  have hbound := hBq q hq
  dsimp only [H] at hbound
  have hg : |renormLapse D Ol rl q| ≤ B := by
    linarith only [hbound,abs_nonneg (r0 q),abs_nonneg (renormDvPhi E r0 phi0 q),
      abs_nonneg (Real.sqrt (r0 q) * partialU E phi0 q)]
  have hr : |r0 q| ≤ B := by
    linarith only [hbound,abs_nonneg (renormLapse D Ol rl q),abs_nonneg (renormDvPhi E r0 phi0 q),
      abs_nonneg (Real.sqrt (r0 q) * partialU E phi0 q)]
  have ht : |renormDvPhi E r0 phi0 q| ≤ B := by
    linarith only [hbound,abs_nonneg (renormLapse D Ol rl q),abs_nonneg (r0 q),
      abs_nonneg (Real.sqrt (r0 q) * partialU E phi0 q)]
  have hp : |Real.sqrt (r0 q) * partialU E phi0 q| ≤ B := by
    linarith only [hbound,abs_nonneg (renormLapse D Ol rl q),abs_nonneg (r0 q),
      abs_nonneg (renormDvPhi E r0 phi0 q)]
  have hh := perturbationError_linear_bound (L := L)
    (g0 := renormLapse E O0 r0 q) (du0 := partialU E phi0 q) (dul := partialU D phil q)
    (dur := partialU D rl q - partialU E r0 q) hrho (hrl q hq) (hr0 q hq) hB0 hg hr ht hp
  have hmax := (((bpPertLoc_maxima hl hb hu hKD hKE hrvl hrv0).2.2 q.2 hq.2).2 q.1 hq.1).2
  exact hh.trans (mul_le_mul_of_nonneg_left hmax hC.le)

end CriticalCollapse.BpChainB
