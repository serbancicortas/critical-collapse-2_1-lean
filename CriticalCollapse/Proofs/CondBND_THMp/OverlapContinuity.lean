module

public import CriticalCollapse.Proofs.BnChainE.MovingCone

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function BnChainD BnChainE

set_option autoImplicit false

private theorem uniform_map_on_compact_range {A E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S : Set A} {K : Set E} {fn : ℕ → A → E} {f : A → E}
    {g : E → F} (hK : IsCompact K) (hf : MapsTo f S K)
    (hg : ∀ p ∈ K, ContinuousAt g p) (h : TendstoUniformlyOn fn f atTop S) :
    TendstoUniformlyOn (fun n x => g (fn n x)) (fun x => g (f x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro η hη
  have hu := hK.uniformContinuousAt_of_continuousAt g hg (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hsubset⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [h δ hδ] with n hn x hx
  exact hsubset (hn x hx) (hf hx)

/-- Uniform comparison of the radius and scalar jets on the overlaps of the
initial cones implies radial C² convergence. The cone endpoints may jump.
Each cone covers the required radial interval, with a strict margin on the
reference cone. -/
theorem bndThmp_radial_limit_of_overlap
    {a X H : ℝ} {Xn : ℕ → ℝ} {rn fn : ℕ → ℝ → ℝ} {r f : ℝ → ℝ}
    (haX : a < X) (haXn : ∀ n, a < Xn n) (hH : 0 < H)
    (hr : ContDiffOn ℝ 3 r (Icc a X)) (hf : ContDiffOn ℝ 2 f (Icc a X))
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (Icc a (Xn n)))
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Icc a (Xn n)))
    (hpos : ∀ x ∈ Icc a X, 0 < derivWithin r (Icc a X) x)
    (hposn : ∀ n, ∀ x ∈ Icc a (Xn n), 0 < derivWithin (rn n) (Icc a (Xn n)) x)
    (hleft : r a = 0) (hleftn : ∀ n, rn n a = 0)
    (hmargin : H < r X) (hcover : ∀ n, H ≤ rn n (Xn n))
    (hR : ∀ j ≤ 2, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc a (min X (Xn n)),
      dist (iteratedDerivWithin j r (Icc a X) x)
        (iteratedDerivWithin j (rn n) (Icc a (Xn n)) x) < δ)
    (hF : ∀ j ≤ 2, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc a (min X (Xn n)),
      dist (iteratedDerivWithin j f (Icc a X) x)
        (iteratedDerivWithin j (fn n) (Icc a (Xn n)) x) < δ) :
    Tendsto (fun n => YClass.ckNorm 2 H
      (fn n ∘ invFunOn (rn n) (Icc a (Xn n)) - f ∘ invFunOn r (Icc a X)))
      atTop (𝓝 0) := by
  let I := Icc (0 : ℝ) H
  let S := Icc a X
  let Sn := fun n => Icc a (Xn n)
  let ξ := invFunOn r S
  let ξn := fun n => invFunOn (rn n) (Sn n)
  obtain ⟨hξ, hm, he⟩ := bnc07_common_segment_chart haX hr hpos hleft hmargin.le
  have hchartn (n : ℕ) :=
    bnc07_common_segment_chart (haXn n) (hrn n) (hposn n) (hleftn n) (hcover n)
  have hsample : ∀ᶠ n in atTop, ∀ ρ ∈ I, ξn n ρ ∈ Icc a (min X (Xn n)) := by
    filter_upwards [hR 0 (by omega) (r X - H) (sub_pos.mpr hmargin)] with n hn ρ hρ
    have hmem := (hchartn n).2.1 hρ
    refine ⟨hmem.1, le_min ?_ hmem.2⟩
    by_contra! hlt
    have hXn : X ≤ Xn n := hlt.le.trans hmem.2
    have hX : X ∈ Sn n := ⟨haX.le, hXn⟩
    have hclose := hn X (by rw [min_eq_left hXn]; exact ⟨haX.le, le_rfl⟩)
    simp only [iteratedDerivWithin_zero, Real.dist_eq] at hclose
    have hgt : H < rn n X := by linarith [(abs_lt.mp hclose).2]
    have hmono : StrictMonoOn (rn n) (Sn n) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hrn n).continuousOn
        (fun x hx => (((hrn n).differentiableOn (by norm_num) x
          (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
        (fun x hx => hposn n x (interior_subset hx))
    have hle := hmono.monotoneOn hX hmem hlt.le
    rw [(hchartn n).2.2 ρ hρ] at hle
    exact (hgt.trans_le (hle.trans hρ.2)).false
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr haX.le)
    ((hr.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuousOn_derivWithin
      (uniqueDiffOn_Icc haX) (by norm_num))
  let c := derivWithin r S z
  have hc : 0 < c := hpos z hz
  have hξlim : TendstoUniformlyOn ξn ξ atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hsample, hR 0 (by omega) (c * δ / 2) (by positivity)] with n hn hclose ρ hρ
    have hx := hn ρ hρ
    have hb := bnc07_inverse_error hc hr.continuousOn
      (fun t ht => (hr.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
      (fun t ht => hmin ht) (hm hρ) ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
      (he ρ hρ) ((hchartn n).2.2 ρ hρ)
      (by simpa only [Real.dist_eq, iteratedDerivWithin_zero] using (hclose _ hx).le)
    rw [show c * δ / 2 / c = δ / 2 by field_simp] at hb
    rw [Real.dist_eq]
    change |ξ ρ - ξn n ρ| ≤ δ / 2 at hb
    linarith
  have sample_limit {g : ℝ → ℝ} {gn : ℕ → ℝ → ℝ}
      (hg : ContinuousOn g S)
      (hclose : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc a (min X (Xn n)),
        dist (g x) (gn n x) < δ) :
      TendstoUniformlyOn (fun n ρ => gn n (ξn n ρ)) (fun ρ => g (ξ ρ)) atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) (δ / 2) (by positivity)
    filter_upwards [hsample, hclose (δ / 2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp hξlim η hη] with n hn hnear hξnear ρ hρ
    have hx := hn ρ hρ
    have h₁ := hcont (ξ ρ) (hm hρ) (ξn n ρ) ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
      (hξnear ρ hρ)
    exact (dist_triangle _ _ _).trans_lt (by linarith [hnear _ hx])
  let rj (j : ℕ) := iteratedDerivWithin j r S
  let fj (j : ℕ) := iteratedDerivWithin j f S
  let rnj (j n : ℕ) := iteratedDerivWithin j (rn n) (Sn n)
  let fnj (j n : ℕ) := iteratedDerivWithin j (fn n) (Sn n)
  have hrc (j : ℕ) (hj : j ≤ 2) : ContinuousOn (rj j) S :=
    (hr.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).continuousOn_iteratedDerivWithin
      (by exact_mod_cast hj) (uniqueDiffOn_Icc haX)
  have hfc (j : ℕ) (hj : j ≤ 2) : ContinuousOn (fj j) S :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc haX)
  let jet (ρ : ℝ) := (rj 1 (ξ ρ), rj 2 (ξ ρ), fj 1 (ξ ρ), fj 2 (ξ ρ))
  let jetn (n : ℕ) (ρ : ℝ) :=
    (rnj 1 n (ξn n ρ), rnj 2 n (ξn n ρ), fnj 1 n (ξn n ρ), fnj 2 n (ξn n ρ))
  have hjc : ContinuousOn jet I :=
    (((hrc 1 (by omega)).comp hξ.continuousOn hm).prodMk
      (((hrc 2 (by omega)).comp hξ.continuousOn hm).prodMk
        (((hfc 1 (by omega)).comp hξ.continuousOn hm).prodMk
          ((hfc 2 (by omega)).comp hξ.continuousOn hm))))
  have hjlim : TendstoUniformlyOn jetn jet atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (sample_limit (hrc 1 (by omega))
      (hR 1 (by omega))) δ hδ, Metric.tendstoUniformlyOn_iff.mp (sample_limit (hrc 2 (by omega))
      (hR 2 (by omega))) δ hδ, Metric.tendstoUniformlyOn_iff.mp (sample_limit (hfc 1 (by omega))
      (hF 1 (by omega))) δ hδ, Metric.tendstoUniformlyOn_iff.mp (sample_limit (hfc 2 (by omega))
      (hF 2 (by omega))) δ hδ] with n h₁ h₂ h₃ h₄ ρ hρ
    simpa only [jet, jetn, Prod.dist_eq, max_lt_iff] using ⟨h₁ ρ hρ, h₂ ρ hρ, h₃ ρ hρ, h₄ ρ hρ⟩
  let C₁ (p : ℝ × ℝ × ℝ × ℝ) := p.2.2.1 / p.1
  let C₂ (p : ℝ × ℝ × ℝ × ℝ) := p.2.2.2 / p.1 ^ 2 - p.2.2.1 * p.2.1 / p.1 ^ 3
  have hnonzero (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ jet '' I) : p.1 ≠ 0 := by
    obtain ⟨ρ, hρ, rfl⟩ := hp
    simpa only [jet, rj, iteratedDerivWithin_one] using (hpos _ (hm hρ)).ne'
  have hC₁ (p) (hp : p ∈ jet '' I) : ContinuousAt C₁ p :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.div
      continuous_fst.continuousAt (hnonzero p hp)
  have hC₂ (p) (hp : p ∈ jet '' I) : ContinuousAt C₂ p := by
    unfold C₂
    apply ContinuousAt.sub
    · exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.div
        (continuous_fst.pow 2).continuousAt (pow_ne_zero 2 (hnonzero p hp))
    · apply ContinuousAt.div _ (continuous_fst.pow 3).continuousAt (pow_ne_zero 3 (hnonzero p hp))
      exact ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_fst.comp continuous_snd)).continuousAt
  have formula {b : ℝ} {s g η : ℝ → ℝ} (hab : a < b)
      (hs : ContDiffOn ℝ 2 s (Icc a b)) (hg : ContDiffOn ℝ 2 g (Icc a b))
      (hη : ContDiffOn ℝ 2 η I) (hm' : MapsTo η I (Icc a b))
      (he' : ∀ ρ ∈ I, s (η ρ) = ρ) (hp : ∀ x ∈ Icc a b, 0 < derivWithin s (Icc a b) x)
      (ρ : ℝ) (hρ : ρ ∈ I) :
      let j := (iteratedDerivWithin 1 s (Icc a b) (η ρ),
        iteratedDerivWithin 2 s (Icc a b) (η ρ),
        iteratedDerivWithin 1 g (Icc a b) (η ρ), iteratedDerivWithin 2 g (Icc a b) (η ρ))
      iteratedDerivWithin 1 (g ∘ η) I ρ = C₁ j ∧
        iteratedDerivWithin 2 (g ∘ η) I ρ = C₂ j := by
    intro j
    obtain ⟨hi₁, hi₂⟩ := bnc07_inverse_jets hab hH hs hη hm' he' hp ρ hρ
    obtain ⟨hg₁, hg₂⟩ := bnc07_composition_jets hab hH hg hη hm' ρ hρ
    refine ⟨?_, ?_⟩
    · rw [hg₁]
      simp only [iteratedDerivWithin_one, hi₁]
      simp only [C₁, j, iteratedDerivWithin_one, div_eq_mul_inv, one_mul]
    · rw [hg₂, iteratedDerivWithin_one, hi₁, hi₂]
      simp only [C₂, j, iteratedDerivWithin_one]
      ring
  have hform := formula haX (hr.of_le (by norm_num)) hf hξ hm he hpos
  have hformn (n : ℕ) := formula (haXn n) ((hrn n).of_le (by norm_num)) (hfn n)
    (hchartn n).1 (hchartn n).2.1 (hchartn n).2.2 (hposn n)
  apply bnc07_ckNorm_of_uniform_jets hH
    (fun n => (hfn n).comp (hchartn n).1 (hchartn n).2.1) (hf.comp hξ hm)
  intro j hj
  interval_cases j
  · simp only [iteratedDerivWithin_zero]
    change TendstoUniformlyOn (fun n ρ => fn n (ξn n ρ)) (fun ρ => f (ξ ρ)) atTop I
    apply sample_limit hf.continuousOn
    simpa only [iteratedDerivWithin_zero] using hF 0 (by omega)
  · exact ((uniform_map_on_compact_range (isCompact_Icc.image_of_continuousOn hjc)
      (mapsTo_image _ _) hC₁ hjlim).congr
        (Eventually.of_forall fun n ρ hρ => (hformn n ρ hρ).1.symm)).congr_right
          (fun ρ hρ => (hform ρ hρ).1.symm)
  · exact ((uniform_map_on_compact_range (isCompact_Icc.image_of_continuousOn hjc)
      (mapsTo_image _ _) hC₂ hjlim).congr
        (Eventually.of_forall fun n ρ hρ => (hformn n ρ hρ).2.symm)).congr_right
          (fun ρ hρ => (hform ρ hρ).2.symm)

end CriticalCollapse.Cond
