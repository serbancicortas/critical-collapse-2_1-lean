module

public import CriticalCollapse.Proofs.BnChainE.NearCentreAmbient
public import CriticalCollapse.Proofs.BnChainE.ShiftedCentre
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Bnc181 BnChainD BnChainE CentreExt GtCt14 Loc4

set_option autoImplicit false

/-- The part of the translated near-centre strip at or below the moving
vertex has uniform order-two jets in the given solution charts. A triangle
ending at the vertex handles the closed edge. The reference solution may
extend below the initial cone to accommodate the translation. -/
theorem bndThmp_translated_lower_strip
    {Λ a q σ ε₀ X₀ : ℝ} {εn Xn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hσ : 0 < σ) (hε₀ : 0 < ε₀)
    (hlim : Tendsto εn atTop (𝓝 ε₀)) (hat : a < Elem.uEps ε₀)
    (hX₀ : Elem.uEps ε₀ < X₀) (hXn : ∀ n, Elem.uEps (εn n) < Xn n)
    (hB : ∀ n,
      let D := bnc04Domain a (Elem.uEps (εn n)) (Xn n)
      IsDoubleNullSolution 3 Λ D (Ω n) (r n) (φ n) ∧
      (∀ p ∈ D, p ∉ centerLine → 0 < r n p) ∧
      ∀ u : ℝ, (u, u) ∈ D → r n (u, u) = 0 ∧ partialV D (r n) (u, u) = 1 / 2 ∧
        Ω n (u, u) = 1 ∧ φ n (u, u) = (1 - εn n) * phiCenterLog q u)
    (hB₀ :
      let D₀ := bnc04Domain (a - σ) (Elem.uEps ε₀) X₀
      IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φ₀ ∧
      (∀ p ∈ D₀, p ∉ centerLine → 0 < r₀ p) ∧
      ∀ u : ℝ, (u, u) ∈ D₀ → r₀ (u, u) = 0 ∧ partialV D₀ r₀ (u, u) = 1 / 2 ∧
        Ω₀ (u, u) = 1 ∧ φ₀ (u, u) = (1 - ε₀) * phiCenterLog q u) :
    let t := Elem.uEps ε₀
    let s := fun n => Elem.uEps (εn n) - t
    let Q := fun n => bnc04Domain (a - s n) t (Xn n - s n)
    let D₀ := bnc04Domain (a - σ) t X₀
    let shift := fun n (p : ℝ × ℝ) => (p.1 + s n, p.2 + s n)
    ∃ w > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a - s n ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ t → p.2 - p.1 ≤ w →
        ‖bnc05Jet (Q n) (r n ∘ shift n) p - bnc05Jet D₀ r₀ p‖ < η ∧
        ‖bnc05Jet (Q n) (fun z => Real.log (Ω n (shift n z))) p -
          bnc05Jet D₀ (fun z => Real.log (Ω₀ z)) p‖ < η ∧
        ‖bnc05Jet (Q n) (φ n ∘ shift n) p - bnc05Jet D₀ φ₀ p‖ < η := by
  intro t s Q D₀ shift
  let l := a - σ
  have ht : t < 0 := Elem.uEps_neg hε₀
  have hlt : l < t := by dsimp [l]; linarith
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, t, sub_self, Function.comp_def] using
      (((Elem.bn01_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hε₀)).tendsto.comp hlim).sub_const t)
  let F := fun n u => (1 - εn n) * phiCenterLog q (u + s n)
  let G := fun u => (1 - ε₀) * phiCenterLog q u
  have hlLog : ContDiffOn ℝ 2 (phiCenterLog q) (Icc l (t - t / 2)) :=
    contDiffOn_const.mul (contDiffOn_id.neg.log (fun _ h => (neg_pos.mpr
      (h.2.trans_lt (by linarith))).ne'))
  have hG : ContDiffOn ℝ 2 G (Icc l t) :=
    contDiffOn_const.mul (hlLog.mono (Icc_subset_Icc_right (by linarith)))
  have hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc l t) := by
    filter_upwards [Metric.tendsto_nhds.mp hs (-t / 2) (by linarith)] with n hn
    have hsn : s n < -t / 2 := by
      rw [Real.dist_eq, sub_zero] at hn
      exact (le_abs_self _).trans_lt hn
    have hlog : ContDiffOn ℝ 2 (fun u : ℝ => Real.log (-(u + s n))) (Icc l t) := by
      apply ContDiffOn.log (by fun_prop)
      intro u hu
      exact (neg_pos.mpr (by linarith [hu.2])).ne'
    exact contDiffOn_const.mul (contDiffOn_const.mul hlog)
  have hj := bndNc_logarithmic_data (q := q) hlt ht hε₀ hlim
  have hshift (n : ℕ) : IsDoubleNullSolution 3 Λ (Q n) (Ω n ∘ shift n) (r n ∘ shift n)
      (φ n ∘ shift n) ∧ (∀ p ∈ Q n, p ∉ centerLine → 0 < r n (shift n p)) ∧
      ∀ u : ℝ, (u, u) ∈ Q n → r n (shift n (u, u)) = 0 ∧
        partialV (Q n) (r n ∘ shift n) (u, u) = 1 / 2 ∧
        Ω n (shift n (u, u)) = 1 ∧ φ n (shift n (u, u)) = F n u := by
    obtain ⟨hsol, hpos, hcen⟩ := hB n
    have hh := bndShift_normalized (s := s n) hsol hpos hcen
    simpa only [s, t, sub_sub_cancel, Q, F, shift, Function.comp_def] using hh
  have hshift₂ : ∀ᶠ n in atTop, IsDoubleNullSolution 2 Λ (Q n) (Ω n ∘ shift n)
      (r n ∘ shift n) (φ n ∘ shift n) ∧
      (∀ p ∈ Q n, p ∉ centerLine → 0 < r n (shift n p)) ∧
      (∀ u, (u, u) ∈ Q n → r n (shift n (u, u)) = 0 ∧
        partialV (Q n) (r n ∘ shift n) (u, u) = 1 / 2 ∧
        Ω n (shift n (u, u)) = 1 ∧ φ n (shift n (u, u)) = F n u) :=
    Eventually.of_forall fun n => ⟨GtMisc.gt19_solution_two (hshift n).1, (hshift n).2⟩
  obtain ⟨w, hw, hwmax, htri⟩ := bndNc_source_triangles hΛ hlt
    (half_pos (sub_pos.mpr hat)) hF hG hj hshift₂ (GtMisc.gt19_solution_two hB₀.1) hB₀.2.1 hB₀.2.2
  refine ⟨w, hw, ?_⟩
  intro η hη
  have hsmall : ∀ᶠ n in atTop, |s n| < min σ ((t - a) / 2) := by
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.mp hs _ (lt_min hσ (half_pos (sub_pos.mpr hat)))
  filter_upwards [hsmall, htri (η / 2) (by positivity)] with n hs' hnear p hp₁ hp₂ hp₃ hp₄
  let u := min p.1 (t - w)
  have hsu : a - s n ≤ u := by
    apply le_min hp₁
    linarith [(abs_lt.mp (hs'.trans_le (min_le_right _ _))).1]
  have hul : l ≤ u := by linarith [(abs_lt.mp (hs'.trans_le (min_le_left _ _))).2]
  have hut : u + w ≤ t := by linarith [min_le_right p.1 (t - w)]
  have hpt : p ∈ centreTriangle u (u + w) := by
    refine ⟨min_le_left _ _, hp₂, ?_⟩
    rcases le_total p.1 (t - w) with h | h
    · dsimp [u]
      rw [min_eq_left h]
      linarith
    · dsimp [u]
      rw [min_eq_right h, sub_add_cancel]
      exact hp₃
  have hI : Icc u (u + w) ⊆ Icc l t := Icc_subset_Icc hul hut
  have htXn : t ≤ Xn n - s n := by dsimp [s, t]; linarith [hXn n]
  have hQ : centreTriangle u (u + w) ⊆ Q n := fun _ h =>
    ⟨hsu.trans h.1, h.2.1.trans (h.2.2.trans hut), h.2.1, h.2.2.trans (hut.trans htXn)⟩
  have hD : centreTriangle u (u + w) ⊆ D₀ := fun _ h =>
    ⟨hul.trans h.1, h.2.1.trans (h.2.2.trans hut), h.2.1, h.2.2.trans (hut.trans hX₀.le)⟩
  obtain ⟨hr, hΩ, hφ⟩ := hnear u hI hQ hD
  have hU := uniqueDiffOn_centreTriangle (show u < u + w by linarith)
  have hcomp {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Q n)) (hg : ContDiffOn ℝ 2 g D₀)
      (hj : JetDist 2 (centreTriangle u (u + w)) f g (η / 2)) :
      ‖bnc05Jet (Q n) f p - bnc05Jet D₀ g p‖ < η := by
    rw [← bnc05_jet_subset hQ hU (hshift n).1.2.1 hf hpt,
      ← bnc05_jet_subset hD hU hB₀.1.2.1 hg hpt]
    exact (bndNc_finite_jet (by positivity) hj hpt).trans_lt (half_lt_self hη)
  have hnsol := (hshift n).1
  refine ⟨hcomp (hnsol.2.2.2.1.of_le (by norm_num)) (hB₀.1.2.2.2.1.of_le (by norm_num)) hr,
    hcomp ((hnsol.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).log
      (fun z hz => (hnsol.2.2.2.2.2.1 z hz).ne'))
      ((hB₀.1.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).log
        (fun z hz => (hB₀.1.2.2.2.2.2.1 z hz).ne')) hΩ,
    hcomp (hnsol.2.2.2.2.1.of_le (by norm_num)) (hB₀.1.2.2.2.2.1.of_le (by norm_num)) hφ⟩

end CriticalCollapse.Cond
