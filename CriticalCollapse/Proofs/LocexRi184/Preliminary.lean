module

public import CriticalCollapse.Proofs.RiBoot.Bootstrap
public import CriticalCollapse.Proofs.LocexRi184.Scaling
public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.RegionI

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set GarfExact

/-- Graph node P:main-proposition-region-i#preliminary-estimates (arXiv v1 L.1117–1120):
A2 gives the lapse difference and both comparison inequalities when its weight is at most one. -/
theorem preliminary_gamma {γ γG w : ℝ} (hγ : 0 < γ) (hG : 0 < γG)
    (hlog : |Real.log γ - Real.log γG| ≤ w) (hw : w ≤ 1) :
    |γ - γG| ≤ 2 * (w * |γG|) ∧
    (Real.exp 1)⁻¹ * |γG| ≤ |γ| ∧ |γ| ≤ Real.exp 1 * |γG| := by
  let x := Real.log γ - Real.log γG
  have hx : |x| ≤ 1 := hlog.trans hw
  have he : Real.exp x = γ / γG := by
    rw [Real.exp_sub, Real.exp_log hγ, Real.exp_log hG]
  have hrepr : γ = Real.exp x * γG := by rw [he]; field_simp
  have hd := Real.abs_exp_sub_one_le hx
  have hl : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr (abs_le.mp hx).1
  have hu : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hx).2
  rw [abs_of_pos hγ, abs_of_pos hG]
  constructor
  · calc
      |γ - γG| = |Real.exp x - 1| * γG := by
        calc
          |γ - γG| = |(Real.exp x - 1) * γG| := by congr 1; rw [hrepr]; ring
          _ = |Real.exp x - 1| * γG := by rw [abs_mul, abs_of_pos hG]
      _ ≤ (2 * w) * γG := mul_le_mul_of_nonneg_right
        (hd.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) hG.le
      _ = 2 * (w * γG) := by ring
  · rw [Real.exp_neg] at hl
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hl hG.le],
      by nlinarith [mul_le_mul_of_nonneg_right hu hG.le]⟩

/-- Graph node P:main-proposition-region-i#preliminary-estimates (arXiv v1 L.1117–1120):
integrating A3 from the zero centre trace gives the exact radius error constant one.
All derivatives are within the solution domain. -/
theorem preliminary_radius {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u v w : ℝ}
    (huv : u ≤ v) (hr : ContDiffOn ℝ 1 r D)
    (hmap : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : r (u,u) = 0)
    (hA3 : ∀ t ∈ Icc u v, |partialV D r (u,t) - 1/2| ≤ w) :
    |r (u,v) - (v-u)/2| ≤ w * |v-u| := by
  have hd : ∀ t ∈ Icc u v,
      HasDerivWithinAt (fun s => r (u,s) - (s-u)/2)
        (partialV D r (u,t) - 1/2) (Icc u v) t := by
    intro t ht
    exact (LocPos.hasDerivWithinAt_sliceV
      ((hr (u,t) (hmap t ht)).differentiableWithinAt (by norm_num)) hmap).sub
      (((hasDerivAt_id t).sub_const u).div_const 2).hasDerivWithinAt
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hA3 t ht)
    (convex_Icc u v) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  simpa only [hz, sub_self, zero_div, sub_zero, Real.norm_eq_abs] using he

/-- Graph node P:main-proposition-region-i#preliminary-estimates (arXiv v1 L.1117–1120;
standing smallness L919): all four preliminary estimates, with the universal comparison
constant 4. The cutoff is selected before the initial time and the solution, and depends
only on the two fixed positive bootstrap exponents. A2 and A3 are assumed on the triangle,
as required by; the centre-initialization theorem is not used as a triangle premise. -/
theorem mainPropositionRegionI_preliminaryEstimates_constantFour (δ₂ δ₃ : ℝ)
    (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ (c Λ lo hi : ℝ), hi < 0 →
    ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
    IsDoubleNullSolution 2 Λ D Ω2 r φ →
    HasCenterData D (fun s => -c * Real.log (-s)) Ω2 r φ →
    RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi ⊆ D →
    (∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |Real.log (Ω2 p / partialV D r p) - Real.log (garfinkleGamma c p)| ≤ |p.1| ^ δ₂) →
    (∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |partialV D r p - 1/2| ≤ |p.1| ^ δ₃) →
    ∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |Ω2 p / partialV D r p - garfinkleGamma c p| ≤ 4 * (|p.1| ^ δ₂ * |garfinkleGamma c p|) ∧
      (4 : ℝ)⁻¹ * |garfinkleGamma c p| ≤ |Ω2 p / partialV D r p| ∧
      |Ω2 p / partialV D r p| ≤ 4 * |garfinkleGamma c p| ∧
      |r p - garfinkleR p| ≤ 4 * (|p.1| ^ δ₃ * |p.2 - p.1|) ∧
      (4 : ℝ)⁻¹ * (|p.1| - |p.2|) ≤ r p ∧
      r p ≤ 4 * (|p.1| - |p.2|) := by
  let U : ℝ := min 1 ((1/4 : ℝ) ^ δ₃⁻¹)
  have hU : 0 < U := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨U, hU, ?_⟩
  intro uIn huIn c Λ lo hi hhi D Ω2 r φ hsol hdata hsub hA2 hA3 p hp
  have hu : p.1 < 0 := hp.1.2.1
  have huv : p.1 ≤ p.2 := hp.1.2.2.1
  have hv : p.2 < 0 := lt_of_le_of_lt hp.2.2.2.2 hhi
  have hpu : |p.1| ≤ U := by
    rw [abs_of_neg hu]
    linarith [hp.1.1, huIn.1]
  have hGp : garfinkleGamma c p = gamma c p := garfinkleGamma_eq c ⟨huv, hv⟩
  rw [hGp]
  have hw₂ : |p.1| ^ δ₂ ≤ 1 := by
    exact Real.rpow_le_one (abs_nonneg _) (hpu.trans (min_le_left _ _)) hδ₂.le
  have hw₃ : |p.1| ^ δ₃ ≤ 1/4 := by
    calc
      |p.1| ^ δ₃ ≤ ((1/4 : ℝ) ^ δ₃⁻¹) ^ δ₃ :=
        Real.rpow_le_rpow (abs_nonneg _) (hpu.trans (min_le_right _ _)) hδ₃.le
      _ = 1/4 := Real.rpow_inv_rpow (by norm_num) hδ₃.ne'
  have hslices : ∀ t ∈ Icc p.1 p.2,
      (p.1,t) ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi := by
    intro t ht
    exact ⟨⟨hp.1.1, hp.1.2.1, ht.1, ht.2.trans hp.1.2.2.2⟩,
      hp.2.1, hp.2.2.1, ht.1, ht.2.trans hp.2.2.2.2⟩
  have hder : 1/4 ≤ partialV D r p := by
    have hh := abs_le.mp (hA3 p hp)
    linarith
  have hγ : 0 < Ω2 p / partialV D r p :=
    div_pos (hsol.2.2.2.2.2.1 p (hsub hp)) (by linarith)
  have hG : 0 < gamma c p := by unfold gamma lapse; positivity
  obtain ⟨hγerr, hγlo, hγhi⟩ := preliminary_gamma hγ hG (by simpa only [hGp] using hA2 p hp) hw₂
  have hz : r (p.1,p.1) = 0 :=
    ((hdata.1 _ (hsub (hslices p.1 (left_mem_Icc.mpr huv)))).2).2 (by simp [centerLine])
  have hrerr := preliminary_radius (w := |p.1| ^ δ₃) huv (hsol.2.2.2.1.of_le (by norm_num))
    (fun t ht => hsub (hslices t ht)) hz (fun t ht => hA3 (p.1,t) (hslices t ht))
  have hrad : |r p - (p.2-p.1)/2| ≤ (p.2-p.1)/4 := by
    have hh := hrerr.trans (mul_le_mul_of_nonneg_right hw₃ (abs_nonneg (p.2-p.1)))
    simp only [Prod.mk.eta, abs_of_nonneg (sub_nonneg.mpr huv)] at hh
    linarith
  have habs : |p.1| - |p.2| = p.2 - p.1 := by rw [abs_of_neg hu, abs_of_neg hv]; ring
  have he4 : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hi4 : (4 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
    (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 he4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) δ₂) (abs_nonneg (gamma c p))]
  · exact (mul_le_mul_of_nonneg_right hi4 (abs_nonneg _)).trans hγlo
  · exact hγhi.trans (mul_le_mul_of_nonneg_right he4 (abs_nonneg _))
  · change |r p - (p.2-p.1)/2| ≤ _
    have hw0 := mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) δ₃) (abs_nonneg (p.2-p.1))
    simp only [Prod.mk.eta] at hrerr
    linarith
  · rw [habs]
    have hh := (abs_le.mp hrad).1
    norm_num at ⊢
    linarith
  · rw [habs]
    have hh := (abs_le.mp hrad).2
    linarith

/-- Graph node P:main-proposition-region-i#preliminary-estimates
(arXiv v1 L.1117–1120; standing smallness L919): the four source estimates
with C chosen from (c, Lambda) before the exponents, initial time and solution.
The proof selects the universal value C=4 and derives the permitted initial-time cutoff. -/
theorem mainPropositionRegionI_preliminaryEstimates (c Λ : ℝ) :
    ∃ C > 0, ∀ δ₂ δ₃ : ℝ, 0 < δ₂ → 0 < δ₃ →
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ (lo hi : ℝ), hi < 0 →
    ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
    IsDoubleNullSolution 2 Λ D Ω2 r φ →
    HasCenterData D (fun s => -c * Real.log (-s)) Ω2 r φ →
    RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi ⊆ D →
    (∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |Real.log (Ω2 p / partialV D r p) - Real.log (garfinkleGamma c p)| ≤ |p.1| ^ δ₂) →
    (∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |partialV D r p - 1/2| ≤ |p.1| ^ δ₃) →
    ∀ p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi,
      |Ω2 p / partialV D r p - garfinkleGamma c p| ≤ C * (|p.1| ^ δ₂ * |garfinkleGamma c p|) ∧
      C⁻¹ * |garfinkleGamma c p| ≤ |Ω2 p / partialV D r p| ∧
      |Ω2 p / partialV D r p| ≤ C * |garfinkleGamma c p| ∧
      |r p - garfinkleR p| ≤ C * (|p.1| ^ δ₃ * |p.2 - p.1|) ∧
      C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧
      r p ≤ C * (|p.1| - |p.2|) := by
  refine ⟨4, by norm_num, ?_⟩
  intro δ₂ δ₃ hδ₂ hδ₃
  obtain ⟨U, hU, h⟩ := mainPropositionRegionI_preliminaryEstimates_constantFour δ₂ δ₃ hδ₂ hδ₃
  exact ⟨U, hU, fun uIn huIn lo hi => h uIn huIn c Λ lo hi⟩

end CriticalCollapse.LocexRi184
