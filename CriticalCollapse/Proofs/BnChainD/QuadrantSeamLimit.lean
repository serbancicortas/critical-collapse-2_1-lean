module

public import CriticalCollapse.Proofs.BnChainD.TranslatedConvergence
public import CriticalCollapse.Proofs.BnChainC.NearCentre

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC

/-- Graph node BNC09-06. If the left-strip width
fits inside the quadrant, both endpoints of the short segment across the
moving seam belong to the same translated quadrant. Uniform convergence
there and continuity of the reference jet remove the clamp on the
entire fixed left strip. -/
theorem bnc0906_left_limit_of_quadrant_and_clamp {a c d δ η : ℝ}
    {cn : ℕ → ℝ} {Fn : ℕ → ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hd : 0 < d) (hη : 0 < η) (hδ : δ ≤ η) (hc : Tendsto cn atTop (𝓝 c)) :
    let Q := Icc 0 η ×ˢ Icc 0 η
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    ContinuousOn (F ∘ bnc0906Translate c) Q →
    TendstoUniformlyOn (fun n => Fn n ∘ bnc0906Translate (cn n))
      (F ∘ bnc0906Translate c) atTop Q →
    TendstoUniformlyOn (fun n p => Fn n (p.1, min p.2 (cn n))) F atTop L →
    TendstoUniformlyOn Fn F atTop L := by
  intro Q L hF hQ hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hquarter : 0 < ε/4 := by positivity
  obtain ⟨σ,hσ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact Q).uniformContinuousOn_of_continuous hF)
    (ε/4) hquarter
  filter_upwards [Metric.tendsto_nhds.mp hc (min η σ) (lt_min hη hσ),
    hc.eventually (lt_mem_nhds (show c-d/2 < c by linarith)),
    Metric.tendstoUniformlyOn_iff.mp hQ (ε/4) hquarter,
    Metric.tendstoUniformlyOn_iff.mp hL (ε/4) hquarter] with n hn hclear hqn hln p hp
  rcases le_or_gt p.2 (cn n) with hleft | hright
  · exact (by simpa only [min_eq_left hleft, Prod.mk.eta] using hln p hp :
      dist (F p) (Fn n p) < ε/4).trans (by linarith)
  have hnear : |cn n-c| < min η σ := by simpa only [Real.dist_eq] using hn
  have hy : p.2-cn n ≤ |cn n-c| := by linarith [hp.1.1.2.2, neg_le_abs (cn n-c)]
  have hx : cn n-p.1 ≤ η := by
    have hgap : p.2-p.1 ≤ δ := hp.1.2
    linarith
  have hx0 : 0 ≤ cn n-p.1 := sub_nonneg.mpr (hp.2.trans hclear.le)
  let x : ℝ × ℝ := (cn n-p.1,0)
  let y : ℝ × ℝ := (cn n-p.1,p.2-cn n)
  have hxQ : x ∈ Q := ⟨⟨hx0,hx⟩,⟨le_rfl,hη.le⟩⟩
  have hyQ : y ∈ Q := ⟨⟨hx0,hx⟩,⟨sub_nonneg.mpr hright.le,
    hy.trans (hnear.le.trans (min_le_left _ _))⟩⟩
  have hxy : dist x y < σ := by
    simp only [x,y,Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hright.le),max_eq_right (sub_nonneg.mpr hright.le)]
    exact hy.trans_lt (hnear.trans_le (min_le_right _ _))
  have hex : bnc0906Translate (cn n) x = (p.1,cn n) := by
    ext <;> dsimp [bnc0906Translate,x] <;> ring
  have hey : bnc0906Translate (cn n) y = p := by
    ext <;> dsimp [bnc0906Translate,y] <;> ring
  have h₁ := hqn x hxQ
  have h₂ := hmod x hxQ y hyQ hxy
  have h₃ := hqn y hyQ
  have h₀ := hln p hp
  simp only [Function.comp_apply,hex,hey] at h₁ h₂ h₃
  rw [min_eq_right hright.le] at h₀
  have hstep := dist_triangle4 (Fn n (p.1,cn n)) (F (bnc0906Translate c x))
    (F (bnc0906Translate c y)) (Fn n p)
  rw [dist_comm (Fn n (p.1,cn n)) (F (bnc0906Translate c x))] at hstep
  exact (dist_triangle _ (Fn n (p.1,cn n)) _).trans_lt (by linarith)

/-- Graph nodes BNC09-06 and BNC09-07.
Choose one transport width before the parameter sequence. Taking the
clearance equal to this width matches the fixed strip in BNC09-06
with the initial curve at half the width in BNC09-07. -/
theorem bnc0907_width_for_full_left_window {a c δ η w₀ : ℝ}
    (hδ : 0 < δ) (hfit : δ ≤ η) (hη : η ≤ c-a) (hw₀ : 0 < w₀) :
    ∃ θ ∈ Ioc 0 w₀, θ ∈ Ioc 0 η ∧ θ ≤ δ/2 ∧ δ ≤ c-a ∧ θ < c-a := by
  have hhalf : 0 < δ/2 := half_pos hδ
  refine ⟨min w₀ (δ/2), ⟨lt_min hw₀ hhalf,min_le_left _ _⟩,
    ⟨lt_min hw₀ hhalf,?_⟩,min_le_right _ _,hfit.trans hη,?_⟩
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

end CriticalCollapse.BnChainD
