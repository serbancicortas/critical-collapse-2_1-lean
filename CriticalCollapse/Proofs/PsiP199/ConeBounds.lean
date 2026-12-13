module

public import CriticalCollapse.Proofs.PsiP199.Bounds

@[expose] public section

namespace CriticalCollapse.PsiP199

open Set MeasureTheory Filter Topology intervalIntegral

/-- On the data cone, `f = γ̄ φ_d'` with `γ̄ = 1 + 2|Λ|∫₀ˢ Ω_d² t dt` (via
MG-DATA-MASS and GT-06): `|f'|, |f''| ≤ ` the data-only bounds in `(‖φ_d‖_{C³}, |Λ|, R)`. -/
theorem cone_f_bounds {R L lam : ℝ} {φd f : ℝ → ℝ} (hR : 0 < R) (hL : 0 < L) (hLR : L ≤ R)
    (hlam : 0 ≤ lam) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hfG : EqOn f (fun s => (1 + 2 * lam * ∫ t in (0 : ℝ)..s, Elem.dataOmega2 R φd t * t) *
      derivWithin φd (Icc 0 R) s) (Icc 0 L)) :
    (∀ y ∈ Icc 0 L, |derivWithin f (Icc 0 L) y| ≤ dataConeD1Bound (c3Norm R φd) lam R) ∧
    (∀ y ∈ Icc 0 L, |derivWithin (derivWithin f (Icc 0 L)) (Icc 0 L) y| ≤
      dataConeD2Bound (c3Norm R φd) lam R) := by
  set N := c3Norm R φd with hN
  set I : Set ℝ := Icc 0 R with hI
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hR
  have hJU : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  have hJI : Icc 0 L ⊆ I := Icc_subset_Icc le_rfl hLR
  set d := derivWithin φd I with hd
  set d1 := derivWithin d I with hd1
  set d2 := derivWithin d1 I with hd2
  have hdc : ContDiffOn ℝ 2 d I := hφd.derivWithin hU (by norm_num)
  have hd1c : ContDiffOn ℝ 1 d1 I := hdc.derivWithin hU (by norm_num)
  have hdD : ∀ x ∈ I, HasDerivWithinAt d (d1 x) I x := fun x hx =>
    ((hdc.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hd1D : ∀ x ∈ I, HasDerivWithinAt d1 (d2 x) I x := fun x hx =>
    ((hd1c.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hNb := c3Norm_bounds hR hφd
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hNb 0 ⟨le_rfl, hR.le⟩).1
  -- the lapse
  set Q : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, s * d s ^ 2 with hQ
  set Om : ℝ → ℝ := fun t => Elem.dataOmega2 R φd t with hOm
  have hOmQ : ∀ t, Om t = Real.exp (Q t) := fun t => rfl
  have hqc : ContinuousOn (fun s => s * d s ^ 2) I :=
    continuousOn_id.mul (hdc.continuousOn.pow 2)
  have hQD : ∀ x ∈ I, HasDerivWithinAt Q (x * d x ^ 2) I x := fun x hx =>
    hasDerivWithinAt_primitive hqc hx
  have hOmD : ∀ x ∈ I, HasDerivWithinAt Om (Om x * (x * d x ^ 2)) I x := fun x hx => by
    exact (hQD x hx).exp
  have hOmc : ContinuousOn Om I := fun x hx => (hOmD x hx).continuousWithinAt
  have hPc : ContinuousOn (fun s => Om s * s) I := hOmc.mul continuousOn_id
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Om s * s with hP
  have hPD : ∀ x ∈ I, HasDerivWithinAt P (Om x * x) I x := fun x hx =>
    hasDerivWithinAt_primitive hPc hx
  set G : ℝ → ℝ := fun s => 1 + 2 * lam * P s with hG
  set G1 : ℝ → ℝ := fun s => 2 * lam * (Om s * s) with hG1
  set G2 : ℝ → ℝ := fun s => 2 * lam * ((Om s * (s * d s ^ 2)) * s + Om s * 1) with hG2
  have hGD : ∀ x ∈ I, HasDerivWithinAt G (G1 x) I x := fun x hx =>
    ((hPD x hx).const_mul (2 * lam)).const_add 1
  have hG1D : ∀ x ∈ I, HasDerivWithinAt G1 (G2 x) I x := fun x hx =>
    ((hOmD x hx).mul (hasDerivWithinAt_id x I)).const_mul (2 * lam)
  set F1x : ℝ → ℝ := fun s => G1 s * d s + G s * d1 s with hF1x
  set F2x : ℝ → ℝ := fun s => G2 s * d s + G1 s * d1 s + (G1 s * d1 s + G s * d2 s) with hF2x
  have hfD : ∀ x ∈ I, HasDerivWithinAt (fun s => G s * d s) (F1x x) I x := fun x hx =>
    (hGD x hx).mul (hdD x hx)
  have hF1D : ∀ x ∈ I, HasDerivWithinAt F1x (F2x x) I x := fun x hx =>
    ((hG1D x hx).mul (hdD x hx)).add ((hGD x hx).mul (hd1D x hx))
  -- identification of the derivatives on `[0,L]`
  have hfG' : EqOn f (fun s => G s * d s) (Icc 0 L) := hfG
  have hder1 : ∀ y ∈ Icc 0 L, derivWithin f (Icc 0 L) y = F1x y := fun y hy =>
    (((hfD y (hJI hy)).mono hJI).congr hfG' (hfG' hy)).derivWithin (hJU y hy)
  have hder2 : ∀ y ∈ Icc 0 L, derivWithin (derivWithin f (Icc 0 L)) (Icc 0 L) y = F2x y :=
    fun y hy =>
    (((hF1D y (hJI hy)).mono hJI).congr (fun z hz => hder1 z hz) (hder1 y hy)).derivWithin
      (hJU y hy)
  -- numerical bounds
  set E := coneLapseBound N R with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hOm0 : ∀ x, 0 < Om x := fun x => Elem.dataOmega2_pos R φd x
  have hdN : ∀ x ∈ I, |d x| ≤ N ∧ |d1 x| ≤ N ∧ |d2 x| ≤ N := hNb
  have hQb : ∀ x ∈ I, Q x ≤ R ^ 2 * N ^ 2 := by
    intro x hx
    have hxR : x ≤ R := hx.2
    have hmono : ∫ s in (0 : ℝ)..x, s * d s ^ 2 ≤ ∫ s in (0 : ℝ)..x, (R * N ^ 2) := by
      refine intervalIntegral.integral_mono_on hx.1
        ((hqc.mono (Icc_subset_Icc le_rfl hxR)).intervalIntegrable_of_Icc hx.1)
        intervalIntegrable_const (fun s hs => ?_)
      have hsd : d s ^ 2 ≤ N ^ 2 := by
        have := (hdN s ⟨hs.1, hs.2.trans hxR⟩).1
        calc d s ^ 2 = |d s| ^ 2 := (sq_abs _).symm
          _ ≤ N ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      exact mul_le_mul (hs.2.trans hxR) hsd (sq_nonneg _) hR.le
    have h2 : ∫ s in (0 : ℝ)..x, (R * N ^ 2) = x * (R * N ^ 2) := by simp; ring
    show ∫ s in (0 : ℝ)..x, s * d s ^ 2 ≤ _
    calc _ ≤ ∫ s in (0 : ℝ)..x, (R * N ^ 2) := hmono
      _ = x * (R * N ^ 2) := h2
      _ ≤ R * (R * N ^ 2) := mul_le_mul_of_nonneg_right hxR (by positivity)
      _ = R ^ 2 * N ^ 2 := by ring
  have hOmb : ∀ x ∈ I, Om x ≤ E := fun x hx => by
    rw [hOmQ]; exact Real.exp_le_exp.2 (hQb x hx)
  have hOmx : ∀ x ∈ I, Om x * x ≤ E * R := fun x hx =>
    mul_le_mul (hOmb x hx) hx.2 hx.1 hE0.le
  have hPb : ∀ x ∈ I, 0 ≤ P x ∧ P x ≤ E * R ^ 2 := by
    intro x hx
    have hxR : x ≤ R := hx.2
    refine ⟨intervalIntegral.integral_nonneg hx.1 (fun s hs =>
      mul_nonneg (hOm0 s).le hs.1), ?_⟩
    have hmono : ∫ s in (0 : ℝ)..x, Om s * s ≤ ∫ s in (0 : ℝ)..x, (E * R) :=
      intervalIntegral.integral_mono_on hx.1
        ((hPc.mono (Icc_subset_Icc le_rfl hxR)).intervalIntegrable_of_Icc hx.1)
        intervalIntegrable_const (fun s hs => hOmx s ⟨hs.1, hs.2.trans hxR⟩)
    have h2 : ∫ s in (0 : ℝ)..x, (E * R) = x * (E * R) := by simp; ring
    show ∫ s in (0 : ℝ)..x, Om s * s ≤ _
    calc _ ≤ ∫ s in (0 : ℝ)..x, (E * R) := hmono
      _ = x * (E * R) := h2
      _ ≤ R * (E * R) := mul_le_mul_of_nonneg_right hxR (by positivity)
      _ = E * R ^ 2 := by ring
  have hGb : ∀ x ∈ I, |G x| ≤ coneGamBarBound N lam R := fun x hx => by
    have := hPb x hx
    simp only [hG, coneGamBarBound, ← hE]
    rw [abs_of_nonneg (by have := this.1; positivity)]
    have : 2 * lam * P x ≤ 2 * lam * (E * R ^ 2) := mul_le_mul_of_nonneg_left this.2 (by positivity)
    nlinarith
  have hG1b : ∀ x ∈ I, |G1 x| ≤ coneGamBarD1Bound N lam R := fun x hx => by
    simp only [hG1, coneGamBarD1Bound, ← hE]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hOm0 x).le hx.1))]
    calc 2 * lam * (Om x * x) ≤ 2 * lam * (E * R) :=
          mul_le_mul_of_nonneg_left (hOmx x hx) (by positivity)
      _ = 2 * lam * E * R := by ring
  have hG2b : ∀ x ∈ I, |G2 x| ≤ coneGamBarD2Bound N lam R := fun x hx => by
    simp only [hG2, coneGamBarD2Bound, ← hE]
    have hd2x : d x ^ 2 ≤ N ^ 2 := by
      calc d x ^ 2 = |d x| ^ 2 := (sq_abs _).symm
        _ ≤ N ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hdN x hx).1 2
    have h0 := hOm0 x
    have t1 : Om x * (x * d x ^ 2) * x ≤ E * (R * N ^ 2) * R := by
      have : x * d x ^ 2 ≤ R * N ^ 2 := mul_le_mul hx.2 hd2x (sq_nonneg _) hR.le
      have h3 : Om x * (x * d x ^ 2) ≤ E * (R * N ^ 2) :=
        mul_le_mul (hOmb x hx) this (mul_nonneg hx.1 (sq_nonneg _)) hE0.le
      exact mul_le_mul h3 hx.2 hx.1 (by positivity)
    have hnn : 0 ≤ 2 * lam * (Om x * (x * d x ^ 2) * x + Om x * 1) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (mul_nonneg h0.le
        (mul_nonneg hx.1 (sq_nonneg _))) hx.1) (by simpa using h0.le))
    rw [abs_of_nonneg hnn]
    have : Om x * (x * d x ^ 2) * x + Om x * 1 ≤ E * R ^ 2 * N ^ 2 + E := by
      have := hOmb x hx
      nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  constructor
  · intro y hy
    rw [hder1 y hy]
    have hyI := hJI hy
    have b1 := hG1b y hyI; have b2 := hGb y hyI
    have b3 := (hdN y hyI)
    calc |F1x y| = |G1 y * d y + G y * d1 y| := rfl
      _ ≤ |G1 y * d y| + |G y * d1 y| := abs_add_le _ _
      _ ≤ coneGamBarD1Bound N lam R * N + coneGamBarBound N lam R * N := by
        rw [abs_mul (G1 y), abs_mul (G y)]
        exact add_le_add (mul_le_mul b1 b3.1 (abs_nonneg _) ((abs_nonneg _).trans b1))
          (mul_le_mul b2 b3.2.1 (abs_nonneg _) ((abs_nonneg _).trans b2))
      _ = dataConeD1Bound N lam R := by simp only [dataConeD1Bound]; ring
  · intro y hy
    rw [hder2 y hy]
    have hyI := hJI hy
    have b1 := hG1b y hyI; have b2 := hGb y hyI; have b0 := hG2b y hyI
    have b3 := (hdN y hyI)
    have t0 : |G2 y * d y| ≤ coneGamBarD2Bound N lam R * N := by
      rw [abs_mul (G2 y)]; exact mul_le_mul b0 b3.1 (abs_nonneg _) ((abs_nonneg _).trans b0)
    have t1 : |G1 y * d1 y| ≤ coneGamBarD1Bound N lam R * N := by
      rw [abs_mul (G1 y)]; exact mul_le_mul b1 b3.2.1 (abs_nonneg _) ((abs_nonneg _).trans b1)
    have t2 : |G y * d2 y| ≤ coneGamBarBound N lam R * N := by
      rw [abs_mul (G y)]; exact mul_le_mul b2 b3.2.2 (abs_nonneg _) ((abs_nonneg _).trans b2)
    calc |F2x y| = |G2 y * d y + G1 y * d1 y + (G1 y * d1 y + G y * d2 y)| := rfl
      _ ≤ |G2 y * d y| + |G1 y * d1 y| + (|G1 y * d1 y| + |G y * d2 y|) := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ coneGamBarD2Bound N lam R * N + coneGamBarD1Bound N lam R * N +
          (coneGamBarD1Bound N lam R * N + coneGamBarBound N lam R * N) := by linarith
      _ = dataConeD2Bound N lam R := by simp only [dataConeD2Bound]; ring

end CriticalCollapse.PsiP199
