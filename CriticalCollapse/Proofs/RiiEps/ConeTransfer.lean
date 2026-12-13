module

public import CriticalCollapse.Proofs.RiiEps.BackgroundShift

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (reviews C-BG and C5):
the explicit per-cone minimum puts the full radius-shift segment in one fixed
background interval, even when the shift has either sign. -/
theorem radius_margin {a b d ρE ρB R W eps epsIn : ℝ}
    (hd : 0 < d) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (he0 : 0 ≤ eps)
    (he : eps ≤ min epsIn (min 1 (d / (2*(R+W+1)))))
    (hρ : a+d ≤ ρB ∧ ρB ≤ b-d)
    (hshift : |ρE-ρB| ≤ R*eps+W*eps^2) :
    eps ≤ epsIn ∧ |ρE-ρB| ≤ d/2 ∧
    ρE ∈ Icc a b ∧ ρB ∈ Icc a b ∧ uIcc ρE ρB ⊆ Icc a b := by
  have he1 : eps ≤ 1 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hep : eps ≤ d/(2*(R+W+1)) :=
    he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdpos : 0 < 2*(R+W+1) := by linarith
  have hemp := (le_div_iff₀ hdpos).mp hep
  have hs2 : eps^2 ≤ eps := by nlinarith
  have hsmall : |ρE-ρB| ≤ d/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs2 hW]
  have ha := (abs_le.mp hsmall).1
  have hb := (abs_le.mp hsmall).2
  have hE : ρE ∈ Icc a b := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hB : ρB ∈ Icc a b := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  refine ⟨he.trans (min_le_left _ _), hsmall, hE, hB, ?_⟩
  have hab : a ≤ b := hB.1.trans hB.2
  rw [← uIcc_of_le hab]
  exact uIcc_subset_uIcc (by simpa [uIcc_of_le hab] using hE)
    (by simpa [uIcc_of_le hab] using hB)

/-- Graph node RIIE2-CIN ( C5):
convert the first-strip common-radius scalar value at N into a paired boundary value,
using the same background derivative and the IIF-R radius displacement. -/
theorem paired_boundary_value {a b ρE ρB eps B C R : ℝ} {fB : ℝ → ℝ} {valueE : ℝ}
    (hab : a < b) (hρE : ρE ∈ Icc a b) (hρB : ρB ∈ Icc a b)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin k fB (Icc a b) x| ≤ B)
    (hB0 : 0 ≤ B) (he0 : 0 ≤ eps)
    (hcin : |valueE - fB ρE| ≤ C*eps)
    (hradius : |ρE-ρB| ≤ R*eps) :
    |valueE - (1-eps)*fB ρB| ≤ (C+B*R+B)*eps := by
  have hs := background_shift hab hρB hρE hfB hB (i := 0) (by omega)
  simp only [iteratedDerivWithin_zero] at hs
  have hbr : |fB ρE-fB ρB| ≤ B*R*eps :=
    hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hradius hB0])
  have hb : |fB ρB| ≤ B := by
    simpa only [iteratedDerivWithin_zero] using hB 0 (by omega) ρB hρB
  calc
    |valueE - (1-eps)*fB ρB| =
      |(valueE-fB ρE)+(fB ρE-fB ρB)+eps*fB ρB| := by congr 1; ring
    _ ≤ |valueE-fB ρE| + |fB ρE-fB ρB| + |eps*fB ρB| :=
      (abs_add_le _ _).trans (by linarith [abs_add_le (valueE-fB ρE) (fB ρE-fB ρB)])
    _ ≤ (C+B*R+B)*eps := by
      rw [abs_mul, abs_of_nonneg he0]
      nlinarith [mul_le_mul_of_nonneg_left hb he0]

/-- Graph node RIIE2-CIN (review C5):
bounded outgoing slopes and quadratic strip width propagate the scalar paired
boundary estimate uniformly through the strip. This supplies scalar order zero. -/
theorem strip_value_from_boundary {wEnd w eps C LE LB : ℝ}
    {FE FB FE' FB' : ℝ → ℝ} (hw : w ∈ Icc wEnd 0)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hLE : 0 ≤ LE) (hLB : 0 ≤ LB)
    (hwidth : |wEnd| ≤ eps^2)
    (hFE : ∀ t ∈ Icc wEnd 0, HasDerivWithinAt FE (FE' t) (Icc wEnd 0) t)
    (hFB : ∀ t ∈ Icc wEnd 0, HasDerivWithinAt FB (FB' t) (Icc wEnd 0) t)
    (hFE' : ∀ t ∈ Icc wEnd 0, |FE' t| ≤ LE)
    (hFB' : ∀ t ∈ Icc wEnd 0, |FB' t| ≤ LB)
    (hboundary : |FE wEnd-(1-eps)*FB wEnd| ≤ C*eps) :
    |FE w-(1-eps)*FB w| ≤ (C+LE+LB)*eps := by
  have hwEnd : wEnd ≤ 0 := hw.1.trans hw.2
  have hwE : wEnd ∈ Icc wEnd 0 := ⟨le_rfl, hwEnd⟩
  have hspan : |w-wEnd| ≤ eps := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
    have he2 : eps^2 ≤ eps := by nlinarith
    rw [abs_of_nonpos hwEnd] at hwidth
    linarith [hw.2]
  have hE := (convex_Icc wEnd 0).norm_image_sub_le_of_norm_hasDerivWithin_le hFE
    (fun t ht => by simpa only [Real.norm_eq_abs] using hFE' t ht) hwE hw
  have hB := (convex_Icc wEnd 0).norm_image_sub_le_of_norm_hasDerivWithin_le hFB
    (fun t ht => by simpa only [Real.norm_eq_abs] using hFB' t ht) hwE hw
  simp only [Real.norm_eq_abs] at hE hB
  have hEeps : |FE w-FE wEnd| ≤ LE*eps :=
    hE.trans (mul_le_mul_of_nonneg_left hspan hLE)
  have hBeps : |FB w-FB wEnd| ≤ LB*eps :=
    hB.trans (mul_le_mul_of_nonneg_left hspan hLB)
  have hscale : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hterm : |(1-eps)*(FB w-FB wEnd)| ≤ LB*eps := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans (by simpa using hBeps)
  calc
    |FE w-(1-eps)*FB w| =
      |(FE wEnd-(1-eps)*FB wEnd)+(FE w-FE wEnd)-(1-eps)*(FB w-FB wEnd)| := by
        congr 1; ring
    _ ≤ |FE wEnd-(1-eps)*FB wEnd|+|FE w-FE wEnd|+|(1-eps)*(FB w-FB wEnd)| :=
      (abs_sub _ _).trans (by linarith [abs_add_le (FE wEnd-(1-eps)*FB wEnd) (FE w-FE wEnd)])
    _ ≤ (C+LE+LB)*eps := by linarith

end CriticalCollapse.RiiEps
