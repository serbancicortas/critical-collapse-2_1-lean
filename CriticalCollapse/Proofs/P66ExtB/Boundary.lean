module

public import CriticalCollapse.Proofs.P66ExtB.Coordinates
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-B (P66-CLOSE §5.2, §4), analytic
component: normalize a radius difference at the outgoing endpoint and
integrate the gammabar-controlled derivative. This is a calculus lemma,
not a replacement for the complete CORNER/STRIP2-G predecessors. -/
theorem radiusDifference_from_endpoint {a b C ε θ : ℝ} {f g : ℝ → ℝ}
    (hb : b < 0) (hC : 0 ≤ C) (he : 0 ≤ ε) (hθ : 0 ≤ θ)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (g u) (Icc a b) u)
    (hfb : f b = 0)
    (hg : ∀ u ∈ Icc a b, |g u| ≤ C*ε*|u|^θ) :
    ∀ u ∈ Icc a b, |f u| ≤ C*ε*|u|^(θ+1) := by
  intro u hu
  have hu0 := hu.2.trans_lt hb
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
  have hbnd : ∀ t ∈ Icc u b, |g t| ≤ C*ε*|u|^θ := by
    intro t ht
    have ht0 := ht.2.trans_lt hb
    have htu : |t| ≤ |u| := by
      rw [abs_of_neg ht0,abs_of_neg hu0]
      linarith [ht.1]
    exact (hg t (hsub ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) htu hθ) (by positivity))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t (hsub ht)).mono hsub)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbnd t (Ico_subset_Icc_self ht))
    b (right_mem_Icc.mpr hu.2)
  have hle : b-u ≤ |u| := by rw [abs_of_neg hu0]; linarith
  have hh : |f u| ≤ C*ε*|u|^θ*(b-u) := by
    simpa only [hfb,zero_sub,Real.norm_eq_abs,abs_neg] using h
  calc
    _ ≤ C*ε*|u|^θ*|u| := hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    _ = _ := by rw [Real.rpow_add (abs_pos.mpr hu0.ne),Real.rpow_one]; ring

/-- Graph node P66-B (P66-CLOSE §5.2, B1), analytic component: the
complete BD-NPHI strip conclusion implies its B1 scalar bound on C0-minus.
The background first-u estimate is an explicit source row, not a premise
renamed as a full exterior-proposition export. The constant is epsilon
independent and the whole strip is retained in the named predecessor. -/
theorem p66B_scalar_of_bdNphi {a α η CH CD ε₀ : ℝ} {b lo : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Dε : ℝ → Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} {φε : ℝ → ℝ × ℝ → ℝ}
    (ha : -1 ≤ a) (hCD : 0 ≤ CD) (hε₀ : ε₀ ≤ 1)
    (hb : ∀ ε ∈ Ioc 0 ε₀, b ε < 0)
    (hlo : ∀ ε ∈ Ioc 0 ε₀, lo ε ≤ 0) (hη : η ≤ 2-α)
    (hBg : ∀ ε ∈ Ioc 0 ε₀, ∀ u ∈ Icc a (b ε),
      |partialU D φ (u,0)| ≤ CH*|u|^(-1 : ℝ))
    (hBdNphi : ∀ ε ∈ Ioc 0 ε₀, ∀ u ∈ Icc a (b ε), ∀ v ∈ Icc (lo ε) 0,
      |partialU (Dε ε) (φε ε) (u,v)-(1-ε)*partialU D φ (u,v)| ≤
        CD*ε*|u|^(1-α-η)) :
    ∀ ε ∈ Ioc 0 ε₀, ∀ u ∈ Icc a (b ε),
      |partialU (Dε ε) (φε ε) (u,0)| ≤ (CH+CD)*|u|^(-1 : ℝ) := by
  intro ε he u hu
  have hu0 := hu.2.trans_lt (hb ε he)
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith [ha.trans hu.1]
  have he1 : ε ≤ 1 := he.2.trans hε₀
  have heabs : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [he.1]
  have hp : |u|^(1-α-η) ≤ |u|^(-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith)
  have hd := hBdNphi ε he u hu 0 ⟨hlo ε he,le_rfl⟩
  have hback : |(1-ε)*partialU D φ (u,0)| ≤ CH*|u|^(-1 : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ 1*(CH*|u|^(-1 : ℝ)) := by gcongr; exact hBg ε he u hu
      _ = _ := one_mul _
  have hdiff : |partialU (Dε ε) (φε ε) (u,0)-(1-ε)*partialU D φ (u,0)| ≤
      CD*|u|^(-1 : ℝ) := by
    calc
      _ ≤ CD*ε*|u|^(1-α-η) := hd
      _ ≤ CD*1*|u|^(-1 : ℝ) := by gcongr
      _ = _ := by ring
  have htriangle := abs_add_le
    (partialU (Dε ε) (φε ε) (u,0)-(1-ε)*partialU D φ (u,0))
    ((1-ε)*partialU D φ (u,0))
  rw [sub_add_cancel] at htriangle
  nlinarith

/-- Graph node P66-B ( §4), analytic component:
source asymptotic radius/slope rows imply B3 with the reviewed threshold. -/
theorem p66B_comparability {u β C r ru : ℝ} (hu : u < 0)
    (hsmall : C*|u|^β ≤ 1/4)
    (hr : |r+u/2| ≤ C*|u|^(β+1)) (hru : |ru+1/2| ≤ C*|u|^β) :
    |u|/4 ≤ r ∧ r ≤ 3*|u|/4 ∧ 1/4 ≤ -ru ∧ -ru ≤ 3/4 := by
  have hx := abs_pos.mpr hu.ne
  rw [Real.rpow_add hx,Real.rpow_one] at hr
  have hm := mul_le_mul_of_nonneg_right hsmall hx.le
  obtain ⟨hrl,hrr⟩ := abs_le.mp hr
  obtain ⟨hul,hur⟩ := abs_le.mp hru
  rw [abs_of_neg hu] at hrl hrr hm ⊢
  exact ⟨by nlinarith,by nlinarith,by linarith,by linarith⟩

end CriticalCollapse.P66ExtB
