module

public import CriticalCollapse.Proofs.RiEps.ScalarPureThird
public import CriticalCollapse.Proofs.RiEps.FiniteMixedRectangle

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.7, G3): all five
source products have the U7 scale. W is the square-root X scale;
the logarithmic radius bound has already been majorised by W squared.
The two radius/lapse scale absorptions remain explicit. -/
theorem scalarWave_pureThird_source_bound
    {B U W R A ru ruu ruuu ruv ruuv pu pv puv puu puuv : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W)
    (hR : R*U ≤ B) (hA : A*U^2 ≤ B*W^2)
    (hru : |ru| ≤ B) (hruu : |ruu| ≤ B*U)
    (hruuu : |ruuu| ≤ B*W^2) (hruv : |ruv| ≤ B*R) (hruuv : |ruuv| ≤ B*A)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*W)
    (hpuv : |puv| ≤ B/U^2*W) (hpuu : |puu| ≤ B/U^2*W)
    (hpuuv : |puuv| ≤ B/U^3*W^3) :
    |-4*ruu*puv-5*ru*puuv-ruuu*pv-ruuv*pu-2*ruv*puu| ≤
      (10*B^2+3*B^3)/U^3*W^3 := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW2 : W ≤ W^2 := by nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hW3 : W^2 ≤ W^3 := by nlinarith only [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hW)]
  have hR' : R ≤ B/U := (le_div_iff₀ hU).2 hR
  have hA' : A ≤ B*W^2/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 hA
  have hruv' := hruv.trans (mul_le_mul_of_nonneg_left hR' hB)
  have hruuv' := hruuv.trans (mul_le_mul_of_nonneg_left hA' hB)
  have hU2 : U^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hUscale : 1/U ≤ 1/U^3 := by
    apply (div_le_div_iff₀ hU (pow_pos hU 3)).2
    nlinarith only [mul_le_mul_of_nonneg_left hU2 hU.le]
  calc
    _ ≤ 4*|ruu| *|puv|+5*|ru| *|puuv|+|ruuu| *|pv|+|ruuv| *|pu|+2*|ruv| *|puu| := by
      have h1 := abs_sub (-4*ruu*puv) (5*ru*puuv)
      have h2 := abs_sub (-4*ruu*puv-5*ru*puuv) (ruuu*pv)
      have h3 := abs_sub (-4*ruu*puv-5*ru*puuv-ruuu*pv) (ruuv*pu)
      have h4 := abs_sub (-4*ruu*puv-5*ru*puuv-ruuu*pv-ruuv*pu) (2*ruv*puu)
      simp only [abs_mul,abs_neg,show |(4:ℝ)| = 4 by norm_num,
        show |(5:ℝ)| = 5 by norm_num,show |(2:ℝ)| = 2 by norm_num] at h1 h2 h3 h4
      linarith only [h1,h2,h3,h4]
    _ ≤ 4*(B*U)*(B/U^2*W)+5*B*(B/U^3*W^3)+
        (B*W^2)*(B/U*W)+(B*(B*W^2/U^2))*(B/U)+2*(B*(B/U))*(B/U^2*W) := by gcongr
    _ = 4*B^2*W*(1/U)+5*B^2/U^3*W^3+B^2*W^3*(1/U)+
        B^3/U^3*W^2+2*B^3/U^3*W := by field_simp
    _ ≤ 4*B^2*W^3*(1/U^3)+5*B^2/U^3*W^3+B^2*W^3*(1/U^3)+
        B^3/U^3*W^3+2*B^3/U^3*W^3 := by gcongr <;> linarith only [hW2,hW3]
    _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.7): centre transport for
the actual third-u scalar jet, allowing a seam and closed-side
rectangles. Differentiability follows from finite C3 and the scalar
equation; the input majorant is for its five lower-order source products. -/
theorem scalarWave_thirdU_transport
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    {u v seam M : ℝ} (huv : u < v) (hseam : seam ∈ Icc u v)
    (hsegment : ∀ t ∈ Icc u v, (u,t) ∈ D) (hr0 : r (u,u) = 0)
    (hp : ∀ t ∈ Icc u v, 1/4 ≤ partialV D r (u,t))
    (hrect : ∀ t ∈ Ioo u v, t ≠ seam → ∃ I J : Set ℝ,
      I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
      u ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ D ∧ (∀ q ∈ I ×ˢ J, r q ≠ 0))
    (hsource : ∀ t ∈ Icc u v,
      |-4*partialU D (partialU D r) (u,t)*partialU D (partialV D phi) (u,t)-
      5*partialU D r (u,t)*partialU D (partialU D (partialV D phi)) (u,t)-
      partialU D (partialU D (partialU D r)) (u,t)*partialV D phi (u,t)-
      partialU D (partialU D (partialV D r)) (u,t)*partialU D phi (u,t)-
      2*partialU D (partialV D r) (u,t)*partialU D (partialU D phi) (u,t)| ≤ M) :
    |partialU D (partialU D (partialU D phi)) (u,v)| ≤ 4*M := by
  let Y := partialU D (partialU D (partialU D phi))
  let Z := partialU D (partialU D (partialU D (partialV D phi)))
  have hY : ContinuousOn Y D :=
    (contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1)
      (contDiffOn_partialU (n := 2) hf hD) hD) hD).continuousOn
  have hcont (f : ℝ × ℝ → ℝ) (hh : ContinuousOn f D) :
      ContinuousOn (fun t => f (u,t)) (Icc u v) :=
    hh.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hrd (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun t => r (u,t)) (partialV D r (u,t)) t := by
    have H := ((hr.differentiableOn (by norm_num)) (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hyd (t : ℝ) (ht : t ∈ Ioo u v) (hts : t ≠ seam) :
      HasDerivAt (fun t => Y (u,t)) (Z (u,t)) t := by
    obtain ⟨I,J,hI,hJ,hIn,hu,htJ,hsub,hrp⟩ := hrect t ht hts
    exact (thirdU_rectangle_of_mixed_regular hD hclosure hI hJ hIn hsub hf
      (fun q hq => scalarMixed_contDiffWithinAt hD hr hf heq (hsub hq) (hrp q hq))
      (show (u,t) ∈ I ×ˢ J from ⟨hu,interior_subset htJ⟩)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp htJ)
  have hpos := RiBoot.rieTL_rhoPositive (hcont r hr.continuousOn) hr0 hrd
    (fun t ht => by linarith only [hp t ⟨ht.1.le,ht.2.le⟩])
  have H := RiBoot.rieTL_bound huv hseam (Or.inl rfl)
    (hcont r hr.continuousOn) hr0 hrd
    (fun t ht => hp t ⟨ht.1.le,ht.2.le⟩) (hcont Y hY)
    (fun t ht hts => (hyd t ht hts).differentiableAt)
    (fun t ht hts => by
      rw [(hyd t ht hts).deriv]
      simpa only [one_mul,Y,Z] using
        scalarWave_thirdU_equation hD hclosure hr hf heq
          (hsegment t ⟨ht.1.le,ht.2.le⟩) (hpos t ⟨ht.1,ht.2.le⟩).ne') hsource
  simpa only [div_one] using H

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.7, U7): a positive
coefficient fixed before fields and cones bounds the actual third-u
scalar jet by U^-3 X^(3/2). All source products are derived from
lower-order radius/scalar rows; finite C3 transport allows a seam. -/
theorem scalarWave_thirdU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 phi D →
      (∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0) →
      ∀ {u v seam U X : ℝ}, u < v → seam ∈ Icc u v →
      0 < U → U ≤ 1 → 1 ≤ X →
      (∀ t ∈ Icc u v, (u,t) ∈ D) → r (u,u) = 0 →
      (∀ t ∈ Ioo u v, t ≠ seam → ∃ I J : Set ℝ,
        I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
        u ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ D ∧ (∀ q ∈ I ×ˢ J, r q ≠ 0)) →
      (∀ t ∈ Icc u v,
        1/4 ≤ partialV D r (u,t) ∧
        |partialU D r (u,t)| ≤ B ∧
        |partialU D (partialU D r) (u,t)| ≤ B*U ∧
        |partialU D (partialU D (partialU D r)) (u,t)| ≤ B*X ∧
        ∃ R A : ℝ, R*U ≤ B ∧ A*U^2 ≤ B*X ∧
          |partialU D (partialV D r) (u,t)| ≤ B*R ∧
          |partialU D (partialU D (partialV D r)) (u,t)| ≤ B*A ∧
          |partialU D phi (u,t)| ≤ B/U ∧
          |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
          |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
          |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
          |partialU D (partialU D (partialV D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ)) →
      |partialU D (partialU D (partialU D phi)) (u,v)| ≤ C/U^3*X^(3/2 : ℝ) := by
  let K := 10*B^2+3*B^3
  let C := 1+4*K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D r phi hD hclosure hr hf heq u v seam U X huv hseam hU hU1 hX hsegment hr0 hrect hrows
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hW2 : (X^(1/2 : ℝ))^2 = X := by
    rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hW3 : (X^(1/2 : ℝ))^3 = X^(3/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hsource (t : ℝ) (ht : t ∈ Icc u v) :
      |-4*partialU D (partialU D r) (u,t)*partialU D (partialV D phi) (u,t)-
      5*partialU D r (u,t)*partialU D (partialU D (partialV D phi)) (u,t)-
      partialU D (partialU D (partialU D r)) (u,t)*partialV D phi (u,t)-
      partialU D (partialU D (partialV D r)) (u,t)*partialU D phi (u,t)-
      2*partialU D (partialV D r) (u,t)*partialU D (partialU D phi) (u,t)| ≤
      K/U^3*X^(3/2 : ℝ) := by
    obtain ⟨_,hru,hruu,hruuu,R,A,hR,hA,hruv,hruuv,hpu,hpv,hpuv,hpuu,hpuuv⟩ := hrows t ht
    have H := scalarWave_pureThird_source_bound hB hU hU1 hW hR
      (by simpa only [hW2] using hA) hru hruu
      (by simpa only [hW2] using hruuu) hruv hruuv hpu hpv hpuv hpuu
      (by simpa only [hW3] using hpuuv)
    simpa only [hW3] using H
  have H := scalarWave_thirdU_transport hD hclosure hr hf heq huv hseam hsegment hr0
    (fun t ht => (hrows t ht).1) hrect hsource
  calc
    _ ≤ 4*(K/U^3*X^(3/2 : ℝ)) := H
    _ = (4*K)/U^3*X^(3/2 : ℝ) := by ring
    _ ≤ C/U^3*X^(3/2 : ℝ) := by gcongr; dsimp only [C]; linarith only []

end CriticalCollapse.RiEps
