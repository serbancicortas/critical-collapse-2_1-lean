module

public import CriticalCollapse.Proofs.RrChainA.ClippedFifthFinite

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull CentreExt Ria279

/-- K4a: the finite local fifth-power coefficient supplies a genuine
supremum on the punctured clipped past. The quantitative step discharges
that supremum while retaining the fifth-power cone contribution. -/
theorem r63b4_closeClippedFifthEnergy {D : Set (ℝ × ℝ)}
    {u v seam d A : ℝ} (huv : u ≤ v) (hus : u ≤ seam) (hv : v < 0)
    (hd : 1/2 ≤ d) (hA : 0 ≤ A)
    {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hzero : ∀ t ∈ Icc u (min v seam),
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ clippedDelta7 u v seam, (q.2-q.1)/4 ≤ r q)
    (hstep : ∀ M ≥ 0,
      (∀ q ∈ clippedDelta7 u v seam,
        clippedEnergy7 D f q.1 q.2 seam ≤ M*improvedWeight d r q) →
      ∀ q ∈ clippedDelta7 u v seam, q.1 < q.2 →
        clippedEnergy7 D f q.1 q.2 seam ≤ (A+M/2)*improvedWeight d r q) :
    clippedEnergy7 D f u v seam ≤ 2*A*improvedWeight d r (u,v) := by
  let Δ := clippedDelta7 u v seam
  let E := fun q : ℝ × ℝ => clippedEnergy7 D f q.1 q.2 seam
  let W := improvedWeight d r
  have hW (q : ℝ × ℝ) (hq : q ∈ Δ) : 0 ≤ W q := by
    have hr := hrad q hq
    have hle := hq.2.1.trans (min_le_left _ _)
    have hr0 : 0 ≤ r q := by linarith only [hr,hle]
    dsimp [W,improvedWeight]
    positivity
  have hdiag (q : ℝ × ℝ) (hq : q ∈ Δ) (heq : q.1 = q.2) : E q = 0 := by
    have hs := hq.2.1.trans (min_le_right _ _)
    simp only [E,clippedEnergy7,← heq,min_eq_left hs,intervalIntegral.integral_same,zero_add]
  have hroot : (u,v) ∈ Δ := ⟨le_rfl,le_min huv hus,le_rfl⟩
  by_cases heq : u = v
  · rw [show clippedEnergy7 D f u v seam = 0 from hdiag _ hroot heq]
    exact mul_nonneg (mul_nonneg (by norm_num) hA) (hW _ hroot)
  have hlt := lt_of_le_of_ne huv heq
  obtain ⟨B,hB,hfinite⟩ := r63b4_clippedFifthEnergyFinite hD hf hsub hzero hrad
  have hU := abs_pos.mpr (huv.trans_lt hv).ne
  have hz (q : ℝ × ℝ) (hq : q ∈ Δ) :=
    c2phiE_Z_lower hv hd (show q ∈ centreTriangle u v from
      ⟨hq.1,hq.2.1.trans (min_le_left _ _),hq.2.2⟩)
  have hWp (q : ℝ × ℝ) (hq : q ∈ Δ) (h : q.1 < q.2) : 0 < W q := by
    have hr := hrad q hq
    have hr0 : 0 < r q := by linarith only [hr,h]
    have hZ := (hz q hq).1
    dsimp [W,improvedWeight]
    positivity
  let S : Set ℝ := {x | ∃ q ∈ Δ, q.1 < q.2 ∧ x = E q/W q}
  have hbd : BddAbove S := by
    refine ⟨B*|u|^2,?_⟩
    rintro x ⟨q,hq,hqt,rfl⟩
    apply (div_le_iff₀ (hWp q hq hqt)).2
    have hm := mul_le_mul_of_nonneg_left (hz q hq).2 hU.le
    rw [mul_inv_cancel₀ hU.ne'] at hm
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hm 2
    rw [one_pow,mul_pow] at hsq
    have hr := hrad q hq
    have hr0 : 0 ≤ r q := by linarith only [hr,hqt]
    have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ B*(r q)^5 by positivity)
    exact (hfinite q hq).trans (by dsimp [W,improvedWeight]; nlinarith only [hh])
  have hmem : E (u,v)/W (u,v) ∈ S := ⟨(u,v),hroot,hlt,rfl⟩
  let M := sSup S
  have hM : 0 ≤ M := (div_nonneg (r63b3srcClipped_energy_nonneg7 huv hus D f)
    (hW _ hroot)).trans (le_csSup hbd hmem)
  have hE (q : ℝ × ℝ) (hq : q ∈ Δ) : E q ≤ M*W q := by
    by_cases he : q.1 = q.2
    · rw [hdiag q hq he]
      exact mul_nonneg hM (hW q hq)
    have hqt := lt_of_le_of_ne (hq.2.1.trans (min_le_left _ _)) he
    exact (div_le_iff₀ (hWp q hq hqt)).1 (le_csSup hbd ⟨q,hq,hqt,rfl⟩)
  have hAbs : M ≤ A+M/2 := csSup_le ⟨_,hmem⟩ (by
    rintro x ⟨q,hq,hqt,rfl⟩
    exact (div_le_iff₀ (hWp q hq hqt)).2 (hstep M hM hE q hq hqt))
  exact (hE _ hroot).trans (mul_le_mul_of_nonneg_right (by linarith only [hAbs]) (hW _ hroot))

end CriticalCollapse.RrChainA
