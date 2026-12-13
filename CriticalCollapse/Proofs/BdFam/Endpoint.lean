module

public import CriticalCollapse.Proofs.BdFam.EndpointBounds
public import CriticalCollapse.Proofs.BdFam.EndpointIdentities

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 BdBondi

/-- Graph node BD-AT0, background half (P65-BONDI-DIFFS section 2.3):
derive all k-family endpoint bounds from the primitive background C0,
first scalar, second radius and second scalar rows. In particular, no
background endpoint k-family bound is assumed. -/
theorem bdAt0_background_of_inputs {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda a M : ℝ} {I : Set ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hM : 1 ≤ M) (hu : ∀ u ∈ I, u < 0)
    (hDomain : ∀ u ∈ I, (u, 0) ∈ D)
    (hBackgroundC0 : ∀ u ∈ I,
      |r (u, 0)| ≤ M * |u| ∧ |bondiGamma D Omega2 r (u, 0)| ≤ M * |u| ^ (-2 : ℝ) ∧
      M⁻¹ * |u| ^ (a + 2) ≤ partialV D r (u, 0))
    (hBackgroundFirstDerivative : ∀ u ∈ I,
      |partialV D phi (u, 0)| ≤ M * |u| ^ (a + 1) ∧
      |partialV D (partialU D phi) (u, 0)| ≤ M * |u| ^ a)
    (hBackgroundRadiusSecond : ∀ u ∈ I,
      |partialV D (partialV D r) (u, 0)| ≤ M * |u| ^ (2 * a + 3))
    (hBackgroundScalarSecond : ∀ u ∈ I,
      |partialV D (partialV D phi) (u, 0)| ≤ M * |u| ^ (2 * a + 2)) :
    ∃ Cb : ℝ,
      Cb = 1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 +
        (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) +
        |Lambda| * M ^ 2 + |Lambda| * (M + M ^ 7) ∧
      0 < Cb ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value D Omega2 r phi (u, 0)| ≤ Cb * |u| ^ (-q.weight) := by
  let G2 := M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)
  let B1 := |Lambda| * M ^ 2
  let B2 := |Lambda| * (M + M ^ 7)
  let Cb := 1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 + G2 + B1 + B2
  have hM0 : 0 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hp2 : 0 ≤ M ^ 2 := by positivity
  have hp35 : 0 ≤ M ^ 3 + M ^ 5 := by positivity
  have hp6 : 0 ≤ M ^ 6 := by positivity
  have hg2 : 0 ≤ G2 := by dsimp [G2]; positivity
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hb2 : 0 ≤ B2 := by dsimp [B2]; positivity
  have hCb : 0 < Cb := by dsimp [Cb]; linarith
  have hCM : M ≤ Cb := by dsimp [Cb]; linarith
  have hCP1 : M ^ 2 ≤ Cb := by dsimp [Cb]; linarith
  have hCP2 : M ^ 3 + M ^ 5 ≤ Cb := by dsimp [Cb]; linarith
  have hCG1 : M ^ 6 ≤ Cb := by dsimp [Cb]; linarith
  have hCG2 : G2 ≤ Cb := by dsimp [Cb]; linarith
  have hCB1 : B1 ≤ Cb := by dsimp [Cb]; linarith
  have hCB2 : B2 ≤ Cb := by dsimp [Cb]; linarith
  refine ⟨Cb, rfl, hCb, fun u huI q => ?_⟩
  have hU : 0 < |u| := abs_pos.mpr (hu u huI).ne
  have hp := hDomain u huI
  have hlow := (hBackgroundC0 u huI).2.2
  have hrv0 : 0 < partialV D r (u, 0) := (by positivity : 0 < M⁻¹ * |u| ^ (a + 2)).trans_le hlow
  have hiv : |(partialV D r (u, 0))⁻¹| ≤ M * |u| ^ (-a - 2) := by
    rw [abs_of_pos (inv_pos.mpr hrv0)]
    apply (inv_le_iff_one_le_mul₀ hrv0).2
    have he : (M⁻¹ * |u| ^ (a + 2)) * (M * |u| ^ (-a - 2)) = 1 := by
      calc
        _ = (M⁻¹ * M) * (|u| ^ (a + 2) * |u| ^ (-a - 2)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hMpos.ne', ← Real.rpow_add hU]; ring_nf; norm_num
    have h := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ M * |u| ^ (-a - 2))
    rw [he] at h
    nlinarith
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hphi2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hbounds := endpoint_scalar_bounds hU
    (by simpa only [Real.rpow_one] using (hBackgroundC0 u huI).1)
    (hBackgroundC0 u huI).2.1 hiv
    (hBackgroundFirstDerivative u huI).1 (hBackgroundScalarSecond u huI)
    (hBackgroundRadiusSecond u huI) (hBackgroundFirstDerivative u huI).2
    (show radial D r phi (u, 0) = _ by simp only [radial, div_eq_mul_inv])
    (endpoint_radial_two hsol.2.1 hr2 hphi2 hp (hv _ hp))
    (endpoint_gamma_one hsol hp (hv _ hp)) (endpoint_gamma_two hsol hv hp)
    (bdBondi_gammabar_radial hsol hp (hi hp)) (bdBondi_gammabar_radial_two hsol hi hv hp)
    (show radial D r (partialU D phi) (u, 0) = _ by simp only [radial, div_eq_mul_inv])
  obtain ⟨hpr1, hpr2, hgr1, hgr2, hbr1, hbr2, hnr1⟩ := hbounds
  have hG := ((hBackgroundC0 u huI).2.1).trans
    (mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ |u| ^ (-2 : ℝ)))
  have hP1 := hpr1.trans (mul_le_mul_of_nonneg_right hCP1 (by positivity))
  have hP2 := hpr2.trans (mul_le_mul_of_nonneg_right hCP2 (by positivity))
  have hG1 := hgr1.trans (mul_le_mul_of_nonneg_right hCG1 (by positivity))
  have hG2 := hgr2.trans (mul_le_mul_of_nonneg_right hCG2 (by positivity))
  have hB1 := hbr1.trans (mul_le_mul_of_nonneg_right hCB1 (by positivity))
  have hB2 := hbr2.trans (mul_le_mul_of_nonneg_right hCB2 (by positivity))
  have hN1 := hnr1.trans (mul_le_mul_of_nonneg_right hCP1 (by positivity))
  cases q with
  | gamma i =>
    fin_cases i
    · simpa [KFamily.value, KFamily.weight] using hG
    · norm_num [KFamily.value, KFamily.weight] at hG1 ⊢; exact hG1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hG2 ⊢; exact hG2
  | gammabar j =>
    fin_cases j
    · simpa [KFamily.value, KFamily.weight] using hB1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hB2 ⊢; exact hB2
  | scalar j =>
    fin_cases j
    · simpa [KFamily.value, KFamily.weight] using hP1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hP2 ⊢; exact hP2
  | radialNull => simpa [KFamily.value, KFamily.weight] using hN1

/-- Graph node BD-AT0 (P65-BONDI-DIFFS section 2.3, BDFAM-CLOSE
section 2.3): all endpoint family sizes, from S2-AT0-E and the primitive
background predecessor rows. The background k-family estimates are
proved in this module; they are not an additional premise. -/
theorem bdAt0_source_of_inputs {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda a M : ℝ} {I : Set ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hM : 1 ≤ M) (hu : ∀ u ∈ I, u < 0)
    (hDomain : ∀ u ∈ I, (u, 0) ∈ D)
    (hBackgroundC0 : ∀ u ∈ I,
      |r (u, 0)| ≤ M * |u| ∧ |bondiGamma D Omega2 r (u, 0)| ≤ M * |u| ^ (-2 : ℝ) ∧
      M⁻¹ * |u| ^ (a + 2) ≤ partialV D r (u, 0))
    (hBackgroundFirstDerivative : ∀ u ∈ I,
      |partialV D phi (u, 0)| ≤ M * |u| ^ (a + 1) ∧
      |partialV D (partialU D phi) (u, 0)| ≤ M * |u| ^ a)
    (hBackgroundRadiusSecond : ∀ u ∈ I,
      |partialV D (partialV D r) (u, 0)| ≤ M * |u| ^ (2 * a + 3))
    (hBackgroundScalarSecond : ∀ u ∈ I,
      |partialV D (partialV D phi) (u, 0)| ≤ M * |u| ^ (2 * a + 2))
    (hS2At0E : ∃ Ce : ℝ, 0 < Ce ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| ≤ Ce * |u| ^ (-q.weight)) :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| + |q.value D Omega2 r phi (u, 0)| ≤
        C8 * |u| ^ (-q.weight) := by
  obtain ⟨Cb, _, hCb, hbound⟩ :=
    bdAt0_background_of_inputs hsol hi hv hM hu hDomain hBackgroundC0
      hBackgroundFirstDerivative hBackgroundRadiusSecond hBackgroundScalarSecond
  exact bdAt0_of_inputs hS2At0E ⟨Cb, hCb, hbound⟩

/-- Graph node BD-AT0, printed weighted-source form (arXiv v1 L.1801):
the primitive scalar input keeps sqrt(r) exactly as printed. Removing
that weight and enlarging the common bound from M to M² are proved. -/
theorem bdAt0_weighted_source_of_inputs {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda a M : ℝ} {I : Set ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hM : 1 ≤ M) (hu : ∀ u ∈ I, u < 0)
    (hDomain : ∀ u ∈ I, (u, 0) ∈ D)
    (hBackgroundC0 : ∀ u ∈ I,
      M⁻¹ * |u| ≤ r (u, 0) ∧ |r (u, 0)| ≤ M * |u| ∧
      |bondiGamma D Omega2 r (u, 0)| ≤ M * |u| ^ (-2 : ℝ) ∧
      M⁻¹ * |u| ^ (a + 2) ≤ partialV D r (u, 0))
    (hBackgroundFirstDerivative : ∀ u ∈ I,
      |partialV D phi (u, 0)| ≤ M * |u| ^ (a + 1) ∧
      |partialV D (partialU D phi) (u, 0)| ≤ M * |u| ^ a)
    (hBackgroundRadiusSecond : ∀ u ∈ I,
      |partialV D (partialV D r) (u, 0)| ≤ M * |u| ^ (2 * a + 3))
    (hBackgroundScalarSecond : ∀ u ∈ I,
      |Real.sqrt (r (u, 0)) * partialV D (partialV D phi) (u, 0)| ≤
        M * |u| ^ (2 * a + 5 / 2))
    (hS2At0E : ∃ Ce : ℝ, 0 < Ce ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| ≤ Ce * |u| ^ (-q.weight)) :
    ∃ C8 : ℝ, 0 < C8 ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| + |q.value D Omega2 r phi (u, 0)| ≤
        C8 * |u| ^ (-q.weight) := by
  have hM0 : 0 < M := by linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hinv : (M ^ 2)⁻¹ ≤ M⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < M ^ 2) hM0).2 hMM
  apply bdAt0_source_of_inputs hsol hi hv (one_le_pow₀ hM) hu hDomain
    (M := M ^ 2) (a := a) (hS2At0E := hS2At0E)
  · intro u huI
    exact ⟨((hBackgroundC0 u huI).2.1).trans
        (mul_le_mul_of_nonneg_right hMM (abs_nonneg u)),
      ((hBackgroundC0 u huI).2.2.1).trans
        (mul_le_mul_of_nonneg_right hMM (by positivity)),
      (mul_le_mul_of_nonneg_right hinv (by positivity)).trans (hBackgroundC0 u huI).2.2.2⟩
  · intro u huI
    exact ⟨((hBackgroundFirstDerivative u huI).1).trans
      (mul_le_mul_of_nonneg_right hMM (by positivity)),
      ((hBackgroundFirstDerivative u huI).2).trans
      (mul_le_mul_of_nonneg_right hMM (by positivity))⟩
  · intro u huI
    exact (hBackgroundRadiusSecond u huI).trans (mul_le_mul_of_nonneg_right hMM (by positivity))
  · intro u huI
    apply remove_sqrt_radius_weight (abs_pos.mpr (hu u huI).ne) hM (hBackgroundC0 u huI).1
    convert hBackgroundScalarSecond u huI using 1 <;> ring_nf

end CriticalCollapse.BdFam
