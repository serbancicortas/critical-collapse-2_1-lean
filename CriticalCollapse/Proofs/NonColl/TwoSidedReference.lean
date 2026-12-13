module

public import CriticalCollapse.Proofs.NonColl.SmoothReference
public import CriticalCollapse.Proofs.Gcc258.Centre

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter Topology Loc4 CentreExt GtCt14
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE section 3.4, BN-07 outline step 1): the smooth centre
reference exists on both temporal sides of the vertex. Its width is
chosen from one fixed compact C2 datum norm before moving the lower
endpoint. No backward cone solution or compatibility premise is used. -/
theorem nonCollapsingData_twoSidedReference
    {Λ t w : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hw : 0 < w)
    (hF : ∃ U ∈ 𝓝 t, ContDiffOn ℝ ∞ F U) :
    ∃ δ ∈ Ioc (0:ℝ) w, ∃ Ω r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ
        (centreTriangle (t-δ) (t+δ)) Ω r φ) ∧
      HasCenterData (centreTriangle (t-δ) (t+δ)) F Ω r φ ∧
      (∀ p ∈ centreTriangle (t-δ) (t+δ), (p.2-p.1)/2 ≤ r p) ∧
      (∀ Y : LocexU203.PaperCentreSolution Λ (t-δ) (t+δ) F,
        EqOn Y.lapse Ω (centreTriangle (t-δ) (t+δ)) ∧
        EqOn Y.radius r (centreTriangle (t-δ) (t+δ)) ∧
        EqOn Y.scalar φ (centreTriangle (t-δ) (t+δ))) := by
  obtain ⟨U,hU,hFU⟩ := hF
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hU
  let a := t-ρ/2
  let b := t+ρ/2
  have hab : a < b := by dsimp [a,b]; linarith
  have hI : Icc a b ⊆ Metric.ball t ρ := by
    intro x hx
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [a,b] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hFs : ContDiffOn ℝ ∞ F (Icc a b) := hFU.mono (hI.trans hball)
  let κ := max 1 (fC2Norm a (b-a) F)
  let M := 4*(1+|Λ|+κ^2)
  let W := min 1 (min (delta14 M) ((2*M)^(-(1/2:ℝ))))
  have hM : 4 ≤ M := by dsimp [M]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hW : 0 < W := lt_min one_pos (lt_min (delta14_properties hM le_rfl).1
    (Real.rpow_pos_of_pos (by linarith) _))
  let δ := min w (min (ρ/4) (W/4))
  have hδ : 0 < δ := lt_min hw (lt_min (by linarith) (by positivity))
  have hδρ : δ ≤ ρ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδW : δ ≤ W/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hal : a ≤ t-δ := by dsimp [a]; linarith
  have hrb : (t-δ)+2*δ ≤ b := by dsimp [b]; linarith
  have hnorm : max 1 (fC2Norm (t-δ) (2*δ) F) ≤ κ := by
    apply max_le_max le_rfl
    apply Smr207.subinterval_norm_le (sub_pos.mpr hab) (by positivity)
      (by simpa using hFs.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)) hal
    simpa using hrb
  have hwidth : 2*δ ≤ W := by linarith
  have hFat : ∀ x ∈ Icc (t-δ) ((t-δ)+2*δ), ContDiffAt ℝ ∞ F x := by
    intro x hx
    have hxI : x ∈ Icc a b := ⟨hal.trans hx.1,hx.2.trans hrb⟩
    exact (hFU.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds (hI hxI))
  obtain ⟨Ω,r,φ,hs,hc,huniq,hr,_⟩ := LocexFrozen208.locexProp_core_of_ggSmr
    LocexFrozen208.ggSmr_premise hΛ (by positivity : 0 < 2*δ) hFat hnorm
    (le_refl M) hwidth
  have hend : (t-δ)+2*δ = t+δ := by ring
  refine ⟨δ,⟨hδ,min_le_left _ _⟩,Ω,r,φ,?_,?_,?_,?_⟩
  · simpa [hend,centerTriangle,centreTriangle] using hs
  · simpa [hend,centerTriangle,centreTriangle] using hc
  · simpa [hend,centerTriangle,centreTriangle] using hr
  · rw [hend] at huniq
    simpa [centerTriangle,centreTriangle] using huniq

end CriticalCollapse.NonColl
