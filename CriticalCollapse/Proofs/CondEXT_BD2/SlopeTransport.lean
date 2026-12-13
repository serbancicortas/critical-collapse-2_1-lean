module

public import CriticalCollapse.Proofs.Remainder.RectangleTransport
public import CriticalCollapse.Proofs.Remainder.ExteriorIdentities

@[expose] public section

namespace CriticalCollapse.Cond

open Set

/-- Transport an absolute terminal slope estimate and a bounded source with
different weights. The terminal term retains its epsilon factor. -/
theorem exterior_slope_transport {a b β η ε C E : ℝ} {f df : ℝ → ℝ}
    (hb : b < 0) (hβ : 1 ≤ β) (hη : η ≤ β)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt f (df u) (Icc a b) u)
    (hsource : ∀ u ∈ Icc a b, |df u| ≤ C * |u|^(β-1))
    (hedge : |f b| ≤ E * ε * |b|^(β-η)) :
    ∀ u ∈ Icc a b, |f u| ≤ (C + E * ε * |u|^(-η)) * |u|^β := by
  intro u hu
  have hu0 := hu.2.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hbu : |b| ≤ |u| := by
    rw [abs_of_neg hb, abs_of_neg hu0]
    exact neg_le_neg hu.2
  have hD : ∀ z ∈ Icc u b, HasDerivWithinAt f (df z) (Icc u b) z := by
    intro z hz
    exact (hderiv z ⟨hu.1.trans hz.1,hz.2⟩).mono (Icc_subset_Icc hu.1 le_rfl)
  have hBound : ∀ z ∈ Ico u b, ‖df z‖ ≤ C * |u|^(β-1) := by
    intro z hz
    rw [Real.norm_eq_abs]
    have hzu : |z| ≤ |u| := by
      rw [abs_of_neg (hz.2.trans hb), abs_of_neg hu0]
      exact neg_le_neg hz.1
    exact (hsource z ⟨hu.1.trans hz.1,hz.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzu (sub_nonneg.mpr hβ)) hC)
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hD hBound b ⟨hu.2,le_rfl⟩
  rw [Real.norm_eq_abs,abs_sub_comm] at H
  have hlen : b-u ≤ |u| := by rw [abs_of_neg hu0]; linarith only [hb]
  have hp : |u|^(β-1)*|u| = |u|^β := by
    calc
      _ = |u|^(β-1)*|u|^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hMove : |f u-f b| ≤ C*|u|^β := by
    calc
      _ ≤ (C*|u|^(β-1))*(b-u) := H
      _ ≤ (C*|u|^(β-1))*|u| := by gcongr
      _ = _ := by rw [mul_assoc,hp]
  have hAtB := hedge.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hbu (sub_nonneg.mpr hη)) (mul_nonneg hE hε))
  calc
    |f u| ≤ |f u-f b| + |f b| := by simpa only [sub_add_cancel] using abs_add_le (f u-f b) (f b)
    _ ≤ C*|u|^β + E*ε*|u|^(β-η) := add_le_add hMove hAtB
    _ = _ := by
      rw [show β-η = -η+β by ring, Real.rpow_add hx]
      ring

/-- The mixed lapse equation transports the terminal estimate on each
outgoing label of the closed comparison rectangle. -/
theorem exterior_logSlope_transport {a b W Λ β η ε S E : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hb : b < 0) (hβ : 1 ≤ β) (hη : η ≤ β)
    (hε : 0 ≤ ε) (hS : 0 ≤ S) (hE : 0 ≤ E) :
    let Q := Icc a b ×ˢ Icc 0 W
    let ω := fun p => Real.log (Ω p)
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ p ∈ Q, |partialU Q φ p| ≤ S/|p.1| ∧
      |partialV Q φ p| ≤ S*|p.1|^β ∧ |Ω p| ≤ S*|p.1|^(β-1)) →
    (∀ v ∈ Icc 0 W, |partialV Q ω (b,v)| ≤ E*ε*|b|^(β-η)) →
    ∀ p ∈ Q, |partialV Q ω p| ≤
      (S^2 + |Λ| * S/2 + E*ε*|p.1|^(-η))*|p.1|^β := by
  intro Q ω hsol hsize hterminal p hp
  have hω : ContDiffOn ℝ 3 ω Q :=
    hsol.2.2.1.log (fun z hz => (hsol.2.2.2.2.2.1 z hz).ne')
  have hvω : ContDiffOn ℝ 2 (partialV Q ω) Q :=
    Calc.contDiffOn_partialV hsol.2.1 hω
  have hderiv (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun u => partialV Q ω (u,p.2))
        (partialU Q (partialV Q ω) (u,p.2)) (Icc a b) u :=
    Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hvω.differentiableOn (by norm_num) _ ⟨hu,hp.2⟩)
  have hsource (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Q (partialV Q ω) (u,p.2)| ≤ (S^2 + |Λ| * S/2)*|u|^(β-1) := by
    have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
    have hz : (u,p.2) ∈ Q := ⟨hu,hp.2⟩
    obtain ⟨hU,hV,hΩ⟩ := hsize _ hz
    have heq := (hsol.2.2.2.2.2.2 _ hz).2.2.1
    change 2 * partialU Q (partialV Q ω) (u,p.2) = _ at heq
    have hs : |partialU Q φ (u,p.2) * partialV Q φ (u,p.2)| ≤ S^2*|u|^(β-1) := by
      rw [abs_mul]
      apply (mul_le_mul hU hV (abs_nonneg _) (by positivity)).trans_eq
      rw [show β = (β-1)+1 by ring, Real.rpow_add hx, Real.rpow_one]
      field_simp
      <;> ring
    have hl : |Λ*Ω (u,p.2)/2| ≤ (|Λ| * S/2)*|u|^(β-1) := by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      calc
        _ ≤ |Λ| * (S*|u|^(β-1)) / 2 := by gcongr
        _ = _ := by ring
    have heq' : partialU Q (partialV Q ω) (u,p.2) =
        -(partialU Q φ (u,p.2)*partialV Q φ (u,p.2)) + Λ*Ω (u,p.2)/2 := by
      linarith only [heq]
    rw [heq']
    exact (abs_add_le _ _).trans (by
      rw [abs_neg,add_mul]
      exact add_le_add hs hl)
  exact exterior_slope_transport hb hβ hη hε (by positivity) hE
    hderiv hsource (hterminal p.2 hp.2) p.1 hp.1

/-- Every label at which the loss weight is at most one lies in a
nondegenerate initial subrectangle where it is at most two. -/
theorem exterior_clip_loss_weight {a b u ε η : ℝ}
    (hab : a < b) (hb : b < 0) (hu : u ∈ Icc a b)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hw : ε*|u|^(-η) ≤ 1) :
    ∃ d ∈ Ioc a b, u ≤ d ∧ ∀ z ∈ Icc a d, ε*|z|^(-η) ≤ 2 := by
  let f : ℝ → ℝ := fun z => ε*|z|^(-η)
  have hf : ContinuousAt f u := continuousAt_const.mul
    (continuousAt_id.abs.rpow_const (Or.inl (abs_pos.mpr (hu.2.trans_lt hb).ne).ne'))
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  let d := min b (u+δ/2)
  have hd : d ∈ Ioc a b :=
    ⟨lt_min hab (by linarith only [hu.1,hδ]), min_le_left _ _⟩
  have hud : u ≤ d := le_min hu.2 (by linarith)
  refine ⟨d,hd,hud,?_⟩
  have hdist : dist d u < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hud)]
    linarith only [min_le_right b (u+δ/2),hδ]
  have hFd := hNear hdist
  rw [Real.dist_eq] at hFd
  have hFd' : f d ≤ 2 := by linarith only [le_abs_self (f d - f u),hFd,hw]
  intro z hz
  have hd0 := hd.2.trans_lt hb
  have hzd : |d| ≤ |z| := by
    rw [abs_of_neg hd0,abs_of_neg (hz.2.trans_lt hd0)]
    exact neg_le_neg hz.2
  exact (mul_le_mul_of_nonneg_left
    (by
      rw [Real.rpow_neg (abs_nonneg _),Real.rpow_neg (abs_nonneg _)]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos (abs_pos.mpr (hz.2.trans_lt hd0).ne) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hd0.ne) _)).mpr
        (Real.rpow_le_rpow (abs_nonneg _) hzd hη)) hε).trans hFd'

end CriticalCollapse.Cond
