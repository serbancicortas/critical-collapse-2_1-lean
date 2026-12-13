module

public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.B0ChainA.CurveSolution
public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.140,L.284): the
actual Region I trace defines a C1 frozen scalar ansatz on Region II. Curve
radius positivity and the nonzero denominator suffice; no ansatz smoothness
or trace derivative is added to the eventual full predecessor interface. -/
theorem h1_ansatz_regular {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ*|uIn|^(b0c n^2+1) < 1)
    {ΩI rI φI : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (B0.regionI n Λ uIn) ΩI rI φI)
    (hCurve : ∀ u ∈ Ico uIn 0,
      0 < rI (u,b0vC n Λ u) ∧
      partialV (B0.regionI n Λ uIn) rI (u,b0vC n Λ u) ≠ 0) :
    let RI := B0.regionI n Λ uIn
    let θC : ℝ → ℝ := fun v => Real.sqrt (rI (uCurve (b0c n) Λ v,v))*
      partialV RI φI (uCurve (b0c n) Λ v,v) /
      partialV RI rI (uCurve (b0c n) Λ v,v)
    let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u)
    ContDiffOn ℝ 1 (phiA (b0c n) Λ θC φC) (B0.regionII n Λ uIn) := by
  dsimp only
  let RI := B0.regionI n Λ uIn
  let θC : ℝ → ℝ := fun v => Real.sqrt (rI (uCurve (b0c n) Λ v,v))*
    partialV RI φI (uCurve (b0c n) Λ v,v)/partialV RI rI (uCurve (b0c n) Λ v,v)
  let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u)
  have hc := b0Par_c_pos n hn
  have hc0 := sq_pos_of_pos hc
  have hgap := glue_curve_gap hΛ huIn hP1
  have hvc : ContDiffOn ℝ 1 (b0vC n Λ) (Iio 0) := by
    have ha : ContDiffOn ℝ 1 (fun u : ℝ => |u|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
    exact contDiffOn_const.mul (ha.rpow_const_of_ne (fun u hu => abs_ne_zero.mpr hu.ne))
  have huc : ContDiffOn ℝ 1 (uCurve (b0c n) Λ) (Iio 0) := by
    have ha : ContDiffOn ℝ 1 (fun u : ℝ => |u|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
    exact (contDiffOn_const.mul (ha.rpow_const_of_ne (fun u hu => abs_ne_zero.mpr hu.ne))).neg
  have hφC : ContDiffOn ℝ 1 φC (Ico uIn 0) := by
    apply (hs.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 φI RI).comp
      (contDiffOn_id.prodMk (hvc.mono (fun _ hu => hu.2)))
    intro u hu
    exact ⟨hu.1,hu.2,(hgap u hu).le,le_rfl⟩
  have hmap : MapsTo (fun v => (uCurve (b0c n) Λ v,v))
      (Ico (vCurve (b0c n) Λ uIn) 0) RI := by
    intro v hv
    have hpC := (Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn (p := (uCurve (b0c n) Λ v,v))).2 ⟨hv,rfl⟩
    obtain ⟨hu,hvEq⟩ := Riid288.mem_curveC_iff_vCurve.mp hpC
    have he : v = b0vC n Λ (uCurve (b0c n) Λ v) :=
      hvEq.trans (hyp51_frozen_curve hn Λ _).symm
    exact ⟨hu.1,hu.2,(hgap _ hu).le.trans_eq he.symm,he.le⟩
  have hpair : ContDiffOn ℝ 1 (fun v => (uCurve (b0c n) Λ v,v))
      (Ico (vCurve (b0c n) Λ uIn) 0) :=
    (huc.mono (fun _ hv => hv.2)).prodMk contDiffOn_id
  have hr : ContDiffOn ℝ 1 (fun v => rI (uCurve (b0c n) Λ v,v))
      (Ico (vCurve (b0c n) Λ uIn) 0) :=
    (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 rI RI).comp hpair hmap
  have hden : ∀ v ∈ Ico (vCurve (b0c n) Λ uIn) 0,
      rI (uCurve (b0c n) Λ v,v) ≠ 0 ∧
      partialV RI rI (uCurve (b0c n) Λ v,v) ≠ 0 := by
    intro v hv
    have hpC := (Riid288.mem_curveC_iff_uCurve hc0 hΛ huIn (p := (uCurve (b0c n) Λ v,v))).2 ⟨hv,rfl⟩
    obtain ⟨hu,hvEq⟩ := Riid288.mem_curveC_iff_vCurve.mp hpC
    have he : v = b0vC n Λ (uCurve (b0c n) Λ v) :=
      hvEq.trans (hyp51_frozen_curve hn Λ _).symm
    simpa only [← he] using And.intro (hCurve _ hu).1.ne' (hCurve _ hu).2
  have hθC : ContDiffOn ℝ 1 θC (Ico (vCurve (b0c n) Λ uIn) 0) :=
    ((hr.sqrt (fun v hv => (hden v hv).1)).mul
      ((Calc.contDiffOn_partialV hs.2.1
        (hs.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 φI RI)).comp hpair hmap)).div
      ((Calc.contDiffOn_partialV hs.2.1
        (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 rI RI)).comp hpair hmap)
      (fun v hv => (hden v hv).2)
  rw [hyp51_frozen_region hn]
  exact (Rii295.phiA_contDiffOn_and_partialV hn hc (b0c_sq_eq n hn) hΛ huIn θC φC hθC hφC).1

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.8,L.140,L.284):
the actual scalar error is C1 on the V-chart region. This regularity is
needed only on finite energy prefixes, and asserts no extension at V=0. -/
theorem h1_error_regular {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    {φV φa : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φV (regionIIV n (b0c n) Λ uIn))
    (ha : ContDiffOn ℝ 1 φa (CriticalCollapse.regionII (b0c n) Λ uIn)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => φV p-φa (p.1,-|p.2|^(2*n)))
      (regionIIV n (b0c n) Λ uIn) := by
  apply hφ.sub
  apply ha.comp
  · have hAbs : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => |p.2|)
        (regionIIV n (b0c n) Λ uIn) :=
      contDiffOn_snd.neg.congr (fun p hp => abs_of_neg
        ((SmallB151.regionIIV_iff (by omega) _ _ _ p).1 hp).2.2.2)
    exact contDiffOn_fst.prodMk (hAbs.pow (2*n)).neg
  · rintro p ⟨q,hq,rfl⟩
    simpa only [SmallB151.negPow_coordV (by omega : 1 ≤ n) hq.2.2.2.le] using hq

end CriticalCollapse.B0ChainA
