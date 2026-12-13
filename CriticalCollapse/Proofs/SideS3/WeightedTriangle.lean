module

public import CriticalCollapse.Proofs.SideS3.WeightedS

/-! # C3X-WL on an ambient closed sideways triangle
Source: L.212–215. The local maximum is unchanged,
while the output derivatives are the frozen derivatives within the ambient triangle.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.D1K0

/-- Graph node C3X-WL (L.212): Π(x) lies in any sideways triangle containing x. -/
lemma past_subset_triangle {t₀ δ ρ t : ℝ} (hp : (ρ,t) ∈ sideTriangle t₀ δ) :
    sideTriangle (t-ρ) (2*ρ) ⊆ sideTriangle t₀ δ := by
  intro q hq
  have hσ : q.1 ∈ Icc 0 ρ := ⟨hq.1,by linarith [hq.2.1]⟩
  have hs : |t-q.2| ≤ ρ-q.1 := abs_le.2 ⟨by linarith [hq.2.2.2],by linarith [hq.2.2.1]⟩
  have h := sideTriangle_cone hp hσ hs
  simpa only [sub_sub_cancel] using h

/-- Graph node C3X-WL (L.212): the normalised supremum is an attained maximum
on the literal source slice, and bounds every value on that slice. -/
theorem sliceMax_is_max {H : ℝ × ℝ → ℝ} {ρ t σ : ℝ}
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) (hσ : σ ∈ Icc 0 ρ) :
    ∃ τ : ℝ, |τ-t| ≤ ρ-σ ∧ sliceMax H ρ t σ = |H (σ,τ)| ∧
      ∀ τ' : ℝ, |τ'-t| ≤ ρ-σ → |H (σ,τ')| ≤ sliceMax H ρ t σ := by
  have hc : ContinuousOn (fun u => |H (σ,t+(ρ-σ)*u)|) (Icc (-1) 1) :=
    (hH.comp (by fun_prop) (fun u hu => slice_mem hσ hu)).abs
  obtain ⟨u,hu,he⟩ := isCompact_Icc.exists_sSup_image_eq
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc
  refine ⟨t+(ρ-σ)*u,?_,he,?_⟩
  · rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sub_nonneg.mpr hσ.2)]
    calc (ρ-σ)*|u| ≤ (ρ-σ)*1 :=
      mul_le_mul_of_nonneg_left (abs_le.2 hu) (sub_nonneg.mpr hσ.2)
      _ = _ := mul_one _
  · intro τ' hτ'
    have hs : |t-τ'| ≤ ρ-σ := by rwa [abs_sub_comm]
    simpa only [sub_sub_cancel] using abs_le_sliceMax hH hσ hs

/-- Graph node C3X-WL: all four bounds with output
partials taken within an arbitrary ambient closed sideways triangle. -/
theorem c3xWL_onTriangle {t₀ δ ρ t : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) (hp : (ρ,t) ∈ sideTriangle t₀ δ) :
    (|partialV (sideTriangle t₀ δ) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle t₀ δ) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialV (sideTriangle t₀ δ) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle t₀ δ) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) := by
  rcases hp.1.eq_or_lt with hρ | hρ
  · change 0 = ρ at hρ
    subst ρ
    rw [gtCtD1_k0_partialU t₀ hδ hH hp,gtCtD1_k0_partialV t₀ hδ hH hp]
    simp [partialU,partialV,fderivWithin_sideS_center hH]
  have hlocal := hH.mono (past_subset_triangle hp)
  have hx : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) := ⟨hρ.le,by linarith,by linarith,by linarith⟩
  have hS0 := sideS_partials hH hp hρ
  have hS1 := sideS_partials hlocal hx hρ
  have hD0 := partials_sideD hδ hH hp
  have hD1 := partials_sideD (by linarith : 0 < 2*ρ) hlocal hx
  have hb := c3xWL_weightedL1 hρ.le hlocal
  simpa only [hS0.1,hS0.2,hD0.1,hD0.2,hS1.1,hS1.2,hD1.1,hD1.2] using hb

end CriticalCollapse.SideS3
