module

public import CriticalCollapse.Proofs.Rho254.Ext2

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Core239 Rho254 intervalIntegral

/-- The cubic Taylor continuation, constructed by integrating the quadratic
continuation of the first within-domain derivative. -/
noncomputable def cubicExtension (R : ℝ) (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  d 0 + ∫ t in (0:ℝ)..x, ext2 R (derivWithin d (Icc 0 R)) t

/-- The continuation has the required C3 data class globally. -/
theorem cubicExtension_contDiff {R : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) : ContDiff ℝ 3 (cubicExtension R d) := by
  have hder := hd.derivWithin (uniqueDiffOn_Icc hR) (m := 2) (by norm_num)
  have hc := ext2_contDiff hR hder
  have hD (x:ℝ) : HasDerivAt (cubicExtension R d) (ext2 R (derivWithin d (Icc 0 R)) x) x := by
    simpa only [cubicExtension] using!
      (hc.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (d 0)
  rw [show (3 : WithTop ℕ∞) = 2+1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hD x).differentiableAt,by simp,?_⟩
  have he : deriv (cubicExtension R d) = ext2 R (derivWithin d (Icc 0 R)) :=
    funext fun x => (hD x).deriv
  rw [he]
  exact hc

/-- The original datum is preserved on its entire closed carrier. -/
theorem cubicExtension_eqOn {R : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) : EqOn (cubicExtension R d) d (Icc 0 R) := by
  have hder := hd.derivWithin (uniqueDiffOn_Icc hR) (m := 2) (by norm_num)
  have hc := ext2_contDiff hR hder
  have he := ext2_eqOn hR hder
  intro x hx
  have hh : (∫ t in (0:ℝ)..x, ext2 R (derivWithin d (Icc 0 R)) t) = d x-d 0 := by
    apply integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hd.continuousOn.mono (Icc_subset_Icc_right hx.2)) _ (hc.continuous.intervalIntegrable 0 x)
    intro z hz
    have hzR : z ∈ Ioo 0 R := ⟨hz.1,hz.2.trans_le hx.2⟩
    rw [he (Ioo_subset_Icc_self hzR)]
    exact (hd.differentiableOn (by norm_num) z (Ioo_subset_Icc_self hzR)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hzR.1 hzR.2)
  dsimp only [cubicExtension]
  rw [hh]
  ring

/-- Past R the continuation is exactly the cubic Taylor polynomial,
with every endpoint derivative taken on the old closed data carrier. -/
theorem cubicExtension_of_ge {R x : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) (hx : R ≤ x) :
    let f := derivWithin d (Icc 0 R)
    cubicExtension R d x = d R+f R*(x-R)+
      taylorFirst R f R*(x-R)^2/2+taylorSecond R f R*(x-R)^3/6 := by
  intro f
  have hder : ContDiffOn ℝ 2 f (Icc 0 R) :=
    hd.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
  have hc := ext2_contDiff hR hder
  have hD (t:ℝ) : HasDerivAt (cubicExtension R d) (ext2 R f t) t := by
    simpa only [cubicExtension,f] using!
      (hc.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (d 0)
  have h1 := integral_eq_sub_of_hasDerivAt (fun t (_ : t ∈ uIcc R x) => hD t)
    (hc.continuous.intervalIntegrable R x)
  let P := fun t:ℝ => d R+f R*(t-R)+taylorFirst R f R*(t-R)^2/2+
    taylorSecond R f R*(t-R)^3/6
  have hp (t:ℝ) : HasDerivAt P
      (f R+taylorFirst R f R*(t-R)+taylorSecond R f R*(t-R)^2/2) t := by
    have hh : HasDerivAt (fun t:ℝ => t-R) 1 t := (hasDerivAt_id t).sub_const R
    convert (((hh.const_mul (f R)).const_add (d R)).add
      ((hh.pow 2).const_mul (taylorFirst R f R) |>.div_const 2)).add
      ((hh.pow 3).const_mul (taylorSecond R f R) |>.div_const 6) using 1 <;> (try dsimp only [P]) <;> ring
  have h2 := integral_eq_sub_of_hasDerivAt (fun t (_ : t ∈ uIcc R x) => hp t)
    ((by fun_prop : Continuous fun t:ℝ => f R+taylorFirst R f R*(t-R)+
      taylorSecond R f R*(t-R)^2/2).intervalIntegrable R x)
  have he : (∫ t in R..x, ext2 R f t) = ∫ t in R..x,
      f R+taylorFirst R f R*(t-R)+taylorSecond R f R*(t-R)^2/2 := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact ext2_of_ge hR hder ht.1
  rw [he,h2,cubicExtension_eqOn hR hd ⟨hR.le,le_rfl⟩] at h1
  dsimp only [P] at h1
  change cubicExtension R d x = P x
  dsimp only [P]
  linarith only [h1]

end CriticalCollapse.MgEndB
