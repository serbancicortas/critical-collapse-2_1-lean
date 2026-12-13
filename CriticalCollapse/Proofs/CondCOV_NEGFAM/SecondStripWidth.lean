module

public import CriticalCollapse.Proofs.BnChainB.SecondStripBoundsOnRetainedCone
public import CriticalCollapse.Proofs.FrontierBP.Background

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA BnChainB DoubleNull Elem FrontierBP GammaCe Geom NCData RrChainD Rrx294

/-- In the common outgoing chart, the incoming radius difference across the
second strip is linear in ε, uniformly down to ε = 0 on the prescribed family. -/
theorem COV_NEGFAM_second_strip_width {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n:ℝ))) {A : ℝ} (hA : 0 < A) :
    ∃ U > 0, ∃ e > 0, ∃ M ≥ (0:ℝ), ∀ u ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0:ℝ) 1,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ, IsB0Solution n Λ u V₀ Ωb rb φb →
    (∀ p ∈ regionExt u V₀, kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤
      partialV (regionExt u V₀) rb p ∧ 0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    HasCurveCData (b0c n) Λ u (regionI (b0c n) Λ u) A (paperLapse n Ωb)
      (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 e, ε < eps1 u →
    let t := uEps ε
    let V := epsilonVSeam n (b0c n) Λ ε
    let L := b0VGamma n t
    let H := bnc01CommonCoordinate n t
    u < t → t < b0vC n Λ t → b0vC n Λ t < 0 → L < V → V < 0 →
    ∀ W ∈ Ioc 0 V₀, let D := kM u t (H W)
    ∀ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ D, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1/2 ∧ Ω p = 1 ∧
      φ p = phiCenterLog (cEps (b0c n) ε) p.1) →
    (∀ y ∈ Icc t (H W), 0 < partialV D r (t,y)) →
    (∀ y ∈ Icc L W, r (t,H y) = rb (t,y) ∧ φ (t,H y) = (1-ε)*φb (t,y)) →
    |r (u,H 0) - r (u,H V)| ≤ M*ε := by
  obtain ⟨U,hU,hU₁,e,he,_,G,hG,_,_,_,_,_,_,B,hB,source⟩ :=
    strip2GJ_prescribedSource_with_exterior_size_data hn hΛ hη hη₁ A hA
  let q := (b0c n)^2
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : 0 < 2*(n:ℝ) := by linarith
  have hq : 0 ≤ q := sq_nonneg _
  have hk : 0 < (q+2)*(2*(n:ℝ))⁻¹ := mul_pos (by linarith) (inv_pos.mpr hn₂)
  obtain ⟨e',he',hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (bn01_rpow_le_eps hk)
  refine ⟨U,hU,min e e',lt_min he he',2*G*B^(2*(n:ℝ))⁻¹,by positivity,?_⟩
  intro u hu V₀ hV Ωb rb φb hBg hExt hCurve ε hε heps t V L H hut htb hb hLV hv W hW D
    Ω r φ hSol hPos hAxis hSlope hTrace
  obtain ⟨K,J,_,_,XL,d,_,_,hInner,hK,_,hTop,_,_,_,_,_,Di,E,_,_,_,_,hCover,
    hSolW,_,hRows,_,_,hWidth,hPow,_⟩ := source u hu V₀ hV Ωb rb φb hBg hExt hCurve ε hε.1
      (hε.2.le.trans (min_le_left _ _)) heps
  let w := tildeV ε q |t| (fun y => E.OmegaSq (t,y)/partialV E.domain E.radius (t,y))
  let W₁ := w V
  let fi := invFunOn w (Icc V 0)
  let rw' := fun p : ℝ × ℝ => d.radius (p.1,K (fi p.2))
  let Dw := strip2 u t W₁
  have hChart := strip2G_actualChartC4 (a := q) E hv hV.1.le
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  have hw : W₁ < 0 := hw0 ▸ hChart.strictMonoOn ⟨le_rfl,hv.le⟩ ⟨hv.le,le_rfl⟩ hv
  have hfiV : fi W₁ = V := hChart.leftInvOn ⟨le_rfl,hv.le⟩
  have hfi0 : fi 0 = 0 := by
    have h : fi (w 0) = 0 := hChart.leftInvOn ⟨hv.le,le_rfl⟩
    rwa [hw0] at h
  have hMatch := bn05_prescribed_radial_overlap (R := fun y => rb (t,y))
    (Φ := fun y => (1-ε)*φb (t,y)) (by omega : 1 ≤ n) hΛ hut htb hb (htb.trans hb) le_rfl
    hW hK hInner d (fun y hy => ⟨(hTop y hy).1,(hTop y hy).2.2⟩)
    hSol hPos hAxis hSlope hTrace
  have hR (y : ℝ) (hy : y ∈ Icc V 0) : r (u,H y) = d.radius (u,K y) :=
    (hMatch u ⟨le_rfl,hut.le⟩ y ⟨hLV.le.trans hy.1,hy.2.trans hW.1.le⟩
      (hCover (show (u,y) ∈ strip2 u t V from ⟨le_rfl,hut.le,hy⟩))).1
  have hLine (y : ℝ) (hy : y ∈ Icc W₁ 0) : (u,y) ∈ Dw := ⟨le_rfl,hut.le,hy⟩
  have hDer (y : ℝ) (hy : y ∈ Icc W₁ 0) : HasDerivWithinAt (fun x => rw' (u,x))
      (partialV Dw rw' (u,y)) (Icc W₁ 0) y :=
    Bnc181.hasDerivWithinAt_slice_v (hSolW.2.2.2.1.differentiableOn (by norm_num) _ (hLine y hy)) hLine
  have hu₁ : |u| ≤ 1 := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1).trans hU₁
  have hBound (y : ℝ) (hy : y ∈ Icc W₁ 0) :
      ‖derivWithin (fun x => rw' (u,x)) (Icc W₁ 0) y‖ ≤ 2*G := by
    obtain ⟨hLo,hHi,_⟩ := hRows.2.2.2 (u,y) (hLine y hy)
    have hG₀ := zero_le_one.trans hG
    have hPos' : 0 ≤ partialV Dw rw' (u,y) := (by positivity : 0 ≤
      G⁻¹*(|u|^(q+2)+|y|^(2*(n:ℝ)-1))).trans hLo
    rw [(hDer y hy).derivWithin (uniqueDiffOn_Icc hw _ hy),Real.norm_of_nonneg hPos']
    have hy₁ : |y| ≤ 1 := (abs_le_abs_of_nonpos hy.2 hy.1).trans hWidth
    exact hHi.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_one (abs_nonneg u) hu₁ (by linarith : 0 ≤ q+2))
      (Real.rpow_le_one (abs_nonneg y) hy₁ (by linarith : 0 ≤ 2*(n:ℝ)-1))) hG₀).trans_eq (by ring))
  have hDist := (convex_Icc W₁ 0).norm_image_sub_le_of_norm_derivWithin_le
    (fun y hy => (hDer y hy).differentiableWithinAt) hBound
    (left_mem_Icc.mpr hw.le) (right_mem_Icc.mpr hw.le)
  change ‖rw' (u,0)-rw' (u,W₁)‖ ≤ 2*G*‖0-W₁‖ at hDist
  simp only [Real.norm_eq_abs,zero_sub,abs_neg,rw',hfi0,hfiV] at hDist
  change |W₁|^(2*(n:ℝ)-1+1) ≤ B*|t|^(q+2) at hPow
  rw [sub_add_cancel] at hPow
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg W₁) _) hPow (inv_pos.mpr hn₂).le
  rw [← Real.rpow_mul (abs_nonneg W₁),mul_inv_cancel₀ hn₂.ne',Real.rpow_one,
    Real.mul_rpow hB (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _)] at hRoot
  have hLin := hRoot.trans (mul_le_mul_of_nonneg_left
    (hSmall (show ε ∈ Ioo 0 e' from ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩))
    (Real.rpow_nonneg hB _))
  rw [hR 0 ⟨hv.le,le_rfl⟩,hR V ⟨le_rfl,hv.le⟩]
  exact hDist.trans ((mul_le_mul_of_nonneg_left hLin (by positivity : 0 ≤ 2*G)).trans_eq
    (mul_assoc _ _ _).symm)

end CriticalCollapse.Cond
