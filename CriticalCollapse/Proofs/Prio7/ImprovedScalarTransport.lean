module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.Ria279.FifthZIntegral
public import CriticalCollapse.Proofs.Ria279.FifthStep
public import CriticalCollapse.Proofs.Rij276.ScalarFirst

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull CentreExt Ria279 Rij276

/-- R63B-4 K4b–K4c (RR-63B-STEPS §5.2). Integrating the improved
weighted mixed derivative on the clipped null segments controls both
first scalar derivatives. The refined outgoing integral keeps the
extra outgoing-coordinate factor, and the incoming boundary term is
the T2-5 weight at the actual clipped endpoint. -/
theorem r63b4_improvedScalarTransport {G : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v a d C A J : ℝ} (huv : u < v) (hua : u ≤ a) (hv : v < 0) (hd : 3/4 ≤ d)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG : UniqueDiffOn ℝ G) (hr : ContDiffOn ℝ 2 r G) (hf : ContDiffOn ℝ 2 f G)
    (hsub : clippedDelta7 u v a ⊆ G)
    (hclose : ∀ t ∈ Ioo u v, (u,t) ∈ closure (interior G))
    (hrad : ∀ q ∈ clippedDelta7 u v a, (q.2-q.1)/4 ≤ r q ∧ r q ≤ r (u,v))
    (hru : ∀ q ∈ clippedDelta7 u v a, |partialU G r q| ≤ 3/4)
    (hrv : ∀ q ∈ clippedDelta7 u v a, |partialV G r q| ≤ 3/4)
    (hCubic : ∀ q ∈ clippedDelta7 u v a,
      |f q| ≤ C*(r q)^3*(|q.1|^(d-1/2)*|q.2|^(-d-1/2)))
    (hcentre : r (u,u) = 0) :
    let w := fun q => Real.sqrt (r q)*f q
    let R := r (u,v)
    let Z := |u|^(d-1/2)*|v|^(-d-1/2)
    (∀ q ∈ clippedDelta7 u v a, q.1 < q.2 →
      |partialU G (partialV G w) q| ≤ A*r q*Real.sqrt (r q)*(|q.1|^(d-1/2)*|q.2|^(-d-1/2))) →
    |partialV G w (min v a,v)| ≤ J*R^2*Real.sqrt R*Z →
    |partialU G f (u,v)| ≤ (4*A+C)*R^2*Z ∧
    |partialV G f (u,v)| ≤ (4*A+J+C)*R^2*Z ∧
    |partialU G w (u,v)| ≤ 4*A*R*Real.sqrt R*Z*|v| := by
  intro w R Z hMixed hCone
  let b := min v a
  let T := clippedDelta7 u v a
  have hub : u ≤ b := le_min huv.le hua
  have hbv : b ≤ v := min_le_left _ _
  have hp : (u,v) ∈ T := ⟨le_rfl,hub,le_rfl⟩
  have hR : 0 < R := by linarith only [(hrad _ hp).1,huv]
  have hTker (q : ℝ × ℝ) (hq : q ∈ T) :=
    (c2phiE_kernel_mono hv (by linarith only [hd] : 1/2 ≤ d)
      (show q ∈ centreTriangle u v from ⟨hq.1,hq.2.1.trans (min_le_left _ _),hq.2.2⟩)).2
  have hr0 (q : ℝ × ℝ) (hq : q ∈ T) : 0 ≤ r q := by
    have hh := hq.2.1.trans (min_le_left _ _)
    linarith only [(hrad q hq).1,hh]
  have hpR (q : ℝ × ℝ) (hq : q ∈ T) (h : q.1 < q.2) : 0 < r q := by
    linarith only [(hrad q hq).1,h]
  have hZero (q : ℝ × ℝ) (hq : q ∈ T) (hz : r q = 0) : f q = 0 :=
    abs_nonpos_iff.mp (by simpa [hz] using hCubic q hq)
  have hLin (q : ℝ × ℝ) (hq : q ∈ T) : |f q| ≤ (C*R^2*Z)*r q := by
    have hh := mul_le_mul (pow_le_pow_left₀ (hr0 q hq) (hrad q hq).2 2)
      (hTker q hq) (by positivity) (sq_nonneg R)
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg hC (hr0 q hq))
    exact (hCubic q hq).trans (by dsimp only [Z]; nlinarith only [h])
  have hSegU (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ T :=
    ⟨le_rfl,le_min ht.1 hua,ht.2⟩
  have hSegV (s : ℝ) (hs : s ∈ Icc u b) : (s,v) ∈ T := ⟨hs.1,hs.2,le_rfl⟩
  have hSegUG (t : ℝ) (ht : t ∈ Icc u v) := hsub (hSegU t ht)
  have hSegVG (s : ℝ) (hs : s ∈ Icc u b) := hsub (hSegV s hs)
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hCZ : 0 ≤ C*R^2*Z := by dsimp [Z]; positivity
  have hContU : ContinuousOn (fun t => partialU G w (u,t)) (Icc u v) := by
    apply ContinuousOn.congr
      (sqrtProduct_expr_continuousOn (hr.continuousOn.comp (by fun_prop) hSegUG)
        (hf.continuousOn.comp (by fun_prop) hSegUG)
        ((contDiffOn_partialU (n := 1) hr hG).continuousOn.comp (by fun_prop) hSegUG)
        ((contDiffOn_partialU (n := 1) hf hG).continuousOn.comp (by fun_prop) hSegUG)
        hCZ (by norm_num) (fun t ht => hr0 _ (hSegU t ht))
        (fun t ht => hLin _ (hSegU t ht)) (fun t ht => hru _ (hSegU t ht)))
    intro t ht
    exact sqrtProduct_partialU hG (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      (hSegUG t ht) (hZero _ (hSegU t ht))
  have hContV : ContinuousOn (fun t => partialV G w (t,v)) (Icc u b) := by
    apply ContinuousOn.congr
      (sqrtProduct_expr_continuousOn (hr.continuousOn.comp (by fun_prop) hSegVG)
        (hf.continuousOn.comp (by fun_prop) hSegVG)
        ((contDiffOn_partialV (n := 1) hr hG).continuousOn.comp (by fun_prop) hSegVG)
        ((contDiffOn_partialV (n := 1) hf hG).continuousOn.comp (by fun_prop) hSegVG)
        hCZ (by norm_num) (fun t ht => hr0 _ (hSegV t ht))
        (fun t ht => hLin _ (hSegV t ht)) (fun t ht => hrv _ (hSegV t ht)))
    intro t ht
    exact sqrtProduct_partialV hG (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      (hSegVG t ht) (hZero _ (hSegV t ht))
  have hInit : partialU G w (u,u) = 0 := by
    have hu : u ∈ Icc u v := ⟨le_rfl,huv.le⟩
    change partialU G (fun q => Real.sqrt (r q)*f q) (u,u) = 0
    rw [sqrtProduct_partialU hG (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      (hSegUG u hu) (hZero _ (hSegU u hu)),hcentre]
    simp
  let L := A*R*Real.sqrt R
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hMaj (q : ℝ × ℝ) (hq : q ∈ T) (h : q.1 < q.2) :
      |partialU G (partialV G w) q| ≤ L*(|q.1|^(d-1/2)*|q.2|^(-d-1/2)) := by
    refine (hMixed q hq h).trans ?_
    dsimp only [L]
    gcongr <;> exact (hrad q hq).2
  have hMajU (t : ℝ) (ht : t ∈ Ioo u v) :
      |partialV G (partialU G w) (u,t)| ≤ L*(|u|^(d-1/2)*|t|^(-d-1/2)) := by
    have ht' : t ∈ Icc u v := ⟨ht.1.le,ht.2.le⟩
    have hq := hSegUG t ht'
    have he := partialUV_comm_withinAt hG hq (((hr _ hq).sqrt
      (hpR _ (hSegU t ht') ht.1).ne').mul (hf _ hq)) (hclose t ht)
    change partialU G (partialV G w) (u,t) = partialV G (partialU G w) (u,t) at he
    rw [← he]
    exact hMaj _ (hSegU t ht') ht.1
  have hDiffU (t : ℝ) (ht : t ∈ Ioo u v) :
      DifferentiableWithinAt ℝ (partialU G w) G (u,t) :=
    (sqrtProduct_partials_differentiable hG hr hf (hSegUG t ⟨ht.1.le,ht.2.le⟩)
      (hpR _ (hSegU t ⟨ht.1.le,ht.2.le⟩) ht.1)).1
  have hDiffV (s : ℝ) (hs : s ∈ Ioo u b) :
      DifferentiableWithinAt ℝ (partialV G w) G (s,v) :=
    (sqrtProduct_partials_differentiable hG hr hf (hSegVG s ⟨hs.1.le,hs.2.le⟩)
      (hpR _ (hSegV s ⟨hs.1.le,hs.2.le⟩) (hs.2.trans_le hbv))).2
  have hBoundU (t : ℝ) (ht : t ∈ Ioo u v) : |partialV G (partialU G w) (u,t)| ≤ L*Z :=
    (hMajU t ht).trans (mul_le_mul_of_nonneg_left (hTker _ (hSegU t ⟨ht.1.le,ht.2.le⟩)) hL)
  have hBoundV (s : ℝ) (hs : s ∈ Ioo u b) : |partialU G (partialV G w) (s,v)| ≤ L*Z :=
    (hMaj _ (hSegV s ⟨hs.1.le,hs.2.le⟩) (hs.2.trans_le hbv)).trans
      (mul_le_mul_of_nonneg_left (hTker _ (hSegV s ⟨hs.1.le,hs.2.le⟩)) hL)
  have hU := outgoing_null_majorant huv.le hContU hSegUG hDiffU hBoundU intervalIntegrable_const
  -- The horizontal trace stays at v, including when its upper endpoint is b.
  have hV' : |partialV G w (u,v)-partialV G w (b,v)| ≤ (b-u)*(L*Z) := by
    have hDer (s : ℝ) (hs : s ∈ Ioo u b) :
        HasDerivAt (fun t => partialV G w (t,v)) (partialU G (partialV G w) (s,v)) s := by
      have hSeg : HasDerivWithinAt (fun t => (t,v)) ((1:ℝ),0) (Icc u b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
      exact ((hDiffV s hs).hasFDerivWithinAt.comp_hasDerivWithinAt s hSeg hSegVG).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
    have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hub hContV
      (fun s hs => (hDer s hs).differentiableAt.differentiableWithinAt)
      (ae_of_all _ fun s hs => by rw [(hDer s hs).deriv, Real.norm_eq_abs]; exact hBoundV s hs)
      intervalIntegrable_const
    simpa only [Real.norm_eq_abs,abs_sub_comm,intervalIntegral.integral_const,smul_eq_mul] using hh
  rw [hInit,sub_zero,intervalIntegral.integral_const,smul_eq_mul] at hU
  have hGap : v-u ≤ 4*R := by linarith only [(hrad _ hp).1]
  have hLZ : 0 ≤ L*Z := by dsimp [Z]; positivity
  have hU' := hU.trans (mul_le_mul_of_nonneg_right hGap hLZ)
  have hV'' := (abs_sub_le (partialV G w (u,v)) (partialV G w (b,v)) 0).trans
    (add_le_add (hV'.trans (mul_le_mul_of_nonneg_right
      ((sub_le_sub_right hbv u).trans hGap) hLZ)) (by simpa only [sub_zero] using hCone))
  simp only [sub_zero] at hV''
  have hVal : |f (u,v)| ≤ 2*C*R*(R^2*Z) :=
    (hCubic _ hp).trans (by dsimp only [Z]; nlinarith only [show 0 ≤ C*R^3*Z by dsimp [Z]; positivity])
  have hPu := sqrtProduct_partialU hG (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
    (hsub hp) (hZero _ hp)
  have hPv := sqrtProduct_partialV hG (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
    (hsub hp) (hZero _ hp)
  have hXu : |partialU G w (u,v)| ≤ Real.sqrt R*(4*A*R^2*Z) := by
    dsimp only [L] at hU'
    exact hU'.trans_eq (by ring)
  have hXv : |partialV G w (u,v)| ≤ Real.sqrt R*((4*A+J)*R^2*Z) := by
    dsimp only [L] at hV''
    exact hV''.trans_eq (by ring)
  have hSq := Real.sq_sqrt hR.le
  have hHZ : 0 ≤ R^2*Z := by dsimp [Z]; positivity
  have hFu := weighted_to_scalar_bound hS hSq hC hHZ (hru _ hp) hVal hPu hXu
  have hFv := weighted_to_scalar_bound hS hSq hC hHZ (hrv _ hp) hVal hPv hXv
  have hInt := c2phiE_Z_integral huv.le hv hd
  have hSuper := outgoing_null_majorant huv.le hContU hSegUG hDiffU hMajU (hInt.1.const_mul L)
  rw [hInit,sub_zero,intervalIntegral.integral_const_mul] at hSuper
  refine ⟨hFu.trans_eq (by ring),hFv.trans_eq (by ring),?_⟩
  exact (hSuper.trans (mul_le_mul_of_nonneg_left hInt.2 hL)).trans_eq (by dsimp only [L,Z]; ring)

end CriticalCollapse.Prio7
