module

public import CriticalCollapse.Proofs.Core239.Compactness

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass

/-- Graph node GT-CT-CORE, A-FP: the exact
sum defining the trace ball is preserved under pointwise convergence of
all three jets, rather than bounding its two summands separately. -/
theorem traceBall_limit {β δ K a : ℝ} {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hfs : ∀ n, fs n ∈ traceBall β δ K a)
    (hf : ContDiffOn ℝ 2 f (Icc 0 δ))
    (hl : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      Tendsto (fun n => iteratedDerivWithin j (fs n) (Icc 0 δ) x) atTop
        (𝓝 (iteratedDerivWithin j f (Icc 0 δ) x))) :
    f ∈ traceBall β δ K a := by
  have hK : 0 ≤ K := by
    have h := (hfs 0).2.2
    linarith [ckNorm_nonneg (k := 2) (ℓ := δ) (f := fs 0),
      Inv216.norm_two_nonneg_holder (γ := β) (δ := δ)
        (G := iteratedDerivWithin 2 (fs 0) (Icc 0 δ))]
  have hb : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j f (Icc 0 δ) x| ≤ K := by
    intro j hj x hx
    apply le_of_tendsto (hl j hj x hx).abs (Eventually.of_forall ?_)
    intro n
    exact (abs_le_ckNorm (hfs n).1.1 hj hx).trans
      ((le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans (hfs n).2.2)
  have hq (x y : ℝ) (hx : x ∈ Icc 0 δ) (hy : y ∈ Icc 0 δ) (_hxy : x ≠ y) :
      Tendsto (fun n => |iteratedDerivWithin 2 (fs n) (Icc 0 δ) x -
        iteratedDerivWithin 2 (fs n) (Icc 0 δ) y| / |x - y| ^ β) atTop
        (𝓝 (|iteratedDerivWithin 2 f (Icc 0 δ) x -
          iteratedDerivWithin 2 f (Icc 0 δ) y| / |x - y| ^ β)) :=
    ((hl 2 le_rfl x hx).sub (hl 2 le_rfl y hy)).abs.div_const _
  have hmix : ∀ j, j ≤ 2 → ∀ z, z ∈ Icc 0 δ → ∀ x, x ∈ Icc 0 δ →
      ∀ y, y ∈ Icc 0 δ → x ≠ y →
      |iteratedDerivWithin j f (Icc 0 δ) z| +
        |iteratedDerivWithin 2 f (Icc 0 δ) x - iteratedDerivWithin 2 f (Icc 0 δ) y| /
          |x - y| ^ β ≤ K := by
    intro j hj z hz x hx y hy hxy
    apply le_of_tendsto ((hl j hj z hz).abs.add (hq x y hx hy hxy))
      (Eventually.of_forall ?_)
    intro n
    exact (add_le_add (abs_le_ckNorm (hfs n).1.1 hj hz)
      (le_csSup (hfs n).1.2 ⟨x, hx, y, hy, hxy, rfl⟩)).trans (hfs n).2.2
  have hs : ∀ j, j ≤ 2 → ∀ z, z ∈ Icc 0 δ →
      holderSemi β δ (iteratedDerivWithin 2 f (Icc 0 δ)) ≤
        K - |iteratedDerivWithin j f (Icc 0 δ) z| := by
    intro j hj z hz
    apply Real.sSup_le _ (sub_nonneg.mpr (hb j hj z hz))
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    linarith [hmix j hj z hz x hx y hy hxy]
  have hsemi := hs 0 (by omega) 0 ⟨le_rfl, hδ.le⟩
  simp only [iteratedDerivWithin_zero] at hsemi
  have hsemiK : holderSemi β δ (iteratedDerivWithin 2 f (Icc 0 δ)) ≤ K := by
    linarith [abs_nonneg (f 0)]
  have hholder : BddAbove (holderSet β δ (iteratedDerivWithin 2 f (Icc 0 δ))) := by
    refine ⟨K, ?_⟩
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have h := hmix 0 (by omega) 0 ⟨le_rfl, hδ.le⟩ x hx y hy hxy
    simp only [iteratedDerivWithin_zero] at h
    linarith [abs_nonneg (f 0)]
  refine ⟨⟨hf, hholder⟩, ?_, ?_⟩
  · have ht := hl 0 (by omega) 0 ⟨le_rfl, hδ.le⟩
    simp only [iteratedDerivWithin_zero] at ht
    exact tendsto_nhds_unique ht
      (by simpa only [(hfs _).2.1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · have hck := ckNorm_le (sub_nonneg.mpr hsemiK)
      (fun j hj z hz => by linarith [hs j hj z hz])
    linarith [hck]

/-- Graph node GT-CT-CORE, A-FP: a sequence
in the source ball has a subsequence converging in C² to a member of
that same ball, with its original sum-norm radius unchanged. -/
theorem traceBall_compact {β δ K a : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) {fs : ℕ → ℝ → ℝ}
    (hfs : ∀ n, fs n ∈ traceBall β δ K a) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧ f ∈ traceBall β δ K a ∧
      ∀ j, j ≤ 2 → TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fs (σ n)) (Icc 0 δ))
        (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ) := by
  have hb : ∀ k j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j (fs k) (Icc 0 δ) x| ≤ K := by
    intro k j hj x hx
    exact (abs_le_ckNorm (hfs k).1.1 hj hx).trans
      ((le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans (hfs k).2.2)
  have hH : ∀ k j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ → ∀ y, y ∈ Icc 0 δ →
      |iteratedDerivWithin j (fs k) (Icc 0 δ) y -
        iteratedDerivWithin j (fs k) (Icc 0 δ) x| ≤ K * |y - x| ^ β := by
    intro k j hj x hx y hy
    by_cases hxy : y = x
    · subst y
      simp only [sub_self, abs_zero]
      positivity
    have ht : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    by_cases hj2 : j = 2
    · subst j
      have hq := le_csSup (hfs k).1.2 ⟨y, hy, x, hx, hxy, rfl⟩
      have hsemi : holderSemi β δ (iteratedDerivWithin 2 (fs k) (Icc 0 δ)) ≤ K := by
        linarith [(hfs k).2.2, ckNorm_nonneg (k := 2) (ℓ := δ) (f := fs k)]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos ht β)).mp (hq.trans hsemi)
    · have hj' : j + 1 ≤ 2 := by omega
      have hreg : DifferentiableOn ℝ (iteratedDerivWithin j (fs k) (Icc 0 δ)) (Icc 0 δ) :=
        (hfs k).1.1.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : j < 2))
          (uniqueDiffOn_Icc hδ)
      have hd : ∀ z ∈ Icc 0 δ,
          |derivWithin (iteratedDerivWithin j (fs k) (Icc 0 δ)) (Icc 0 δ) z| ≤ K := by
        intro z hz
        rw [← iteratedDerivWithin_succ]
        exact hb k (j + 1) hj' z hz
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hreg z hz).hasDerivWithinAt)
        (fun z hz => by simpa only [Real.norm_eq_abs] using hd z hz)
        (convex_Icc (0 : ℝ) δ) hx hy
      have ht1 : |y - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hp : |y - x| ≤ |y - x| ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1
      have hm' : |iteratedDerivWithin j (fs k) (Icc 0 δ) y -
          iteratedDerivWithin j (fs k) (Icc 0 δ) x| ≤ K * |y - x| :=
        by simpa only [Real.norm_eq_abs] using hm
      exact hm'.trans (mul_le_mul_of_nonneg_left hp hK)
  obtain ⟨σ, f, hσ, hf, hl⟩ := compactJets hδ hβ 2 fs (fun k => (hfs k).1.1) hb hH
  exact ⟨σ, f, hσ, traceBall_limit hδ (fun k => hfs (σ k)) hf
    (fun j hj x hx => (hl j hj).tendsto_at hx), hl⟩

end CriticalCollapse.Core239
