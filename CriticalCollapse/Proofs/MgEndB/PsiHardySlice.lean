module

public import CriticalCollapse.Proofs.MgEndB.TruncatedHardy
public import CriticalCollapse.Proofs.MgEndB.PsiEnergies
public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity
public import CriticalCollapse.Proofs.Mgp282.StepA

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSIp#gronwall, MASS-GAP L1156: the geometric Psi error on
an actual positive cutoff slice is a slice-energy term plus an explicit
vanishing inner-boundary error. All radial regularity is derived from
MG-PSI-REG, with the frozen within-domain derivatives. -/
theorem psi_hardy_slice {k : ℕ} {Λ R a t ε σ M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ht : t ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (t,a))) (hR : r (t,a) ≤ R)
    (hσ : 0 < σ)
    (hM : |partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,ε)| ≤ M) :
    let U := bondiImage D r a
    let ps := psi U (bondiW D r φ a)
    (∫ y in ε..r (t,a), ps (uB D r t,y)^2/y^(1+σ)) ≤
      (2/σ)^2*R*psiSlice D r φ a σ ε t + (2/σ)*M^2*ε^(3-σ) := by
  intro U ps
  let s := uB D r t
  let B := r (t,a)
  let V := BondiS210.bondiImage D r (deltaP a \ centerLine)
  let wo := BondiS210.bondiW D r φ (deltaP a \ centerLine)
  let f := fun y => ps (s,y)
  let g := fun y => partialV U ps (s,y)
  have hmap : MapsTo (fun y:ℝ => (s,y)) (Icc ε B) V := by
    intro y hy
    exact cutoffBondi_subset_sdiff hd hDp hv ht.1 ht.2 hε.1
      ⟨t,⟨ht.1,le_rfl⟩,rfl,hy⟩
  have hreg := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hfc : ContinuousOn f (Icc ε B) := hreg.2.1.comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  have hgc : ContinuousOn g (Icc ε B) := hreg.2.2.1.comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  have hder : ∀ y ∈ Ioo ε B, HasDerivAt f (g y) y := by
    intro y hy
    have hp := Ioo_subset_Icc_self hy
    have hr := (mgPsiRegStepA hΛ hd hf hDp (deltaP_past (R:=R)) hv
      (Mixed204.deltaT_uniqueDiffOn ha)).1.1
    have hh := MassGap194.line_deriv (hr (s,y) (hmap hp)) hmap
    rw [(bondiW_sdiff_fields hΛ hd ha hDp hv (hmap hp)).2.2.2] at hh
    have he := hh.congr (fun z hz => (bondiW_sdiff_fields hΛ hd ha hDp hv (hmap hz)).2.2.1.symm)
      ((bondiW_sdiff_fields hΛ hd ha hDp hv (hmap hp)).2.2.1.symm)
    exact he.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hh := psi_truncated_hardy (p:=σ-1) (by linarith only [hσ]) hfc hgc hder hε.1 hε.2
  rw [show σ-1+2 = 1+σ by ring,show σ-1+1 = σ by ring] at hh
  have hc (p:ℝ) : ContinuousOn (fun y:ℝ => y^p) (Icc ε B) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hε.1.trans_le hy.1).ne')
  have hi := ((hc (-(σ-1))).mul (hgc.pow 2)).intervalIntegrable_of_Icc (μ:=volume) hε.2
  have hiS := ((hc (-σ)).mul (hgc.pow 2)).intervalIntegrable_of_Icc (μ:=volume) hε.2
  have hmajor : (∫ y in ε..B, g y^2/y^(σ-1)) ≤ R*(∫ y in ε..B, y^(-σ)*g y^2) := by
    have hm := intervalIntegral.integral_mono_on hε.2 hi (hiS.const_mul R) (fun y hy => ?_)
    swap
    · have hy0 := hε.1.trans_le hy.1
      have hp : y^(-(σ-1)) = y*y^(-σ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]
        congr 1; ring
      change y^(-(σ-1))*g y^2 ≤ R*(y^(-σ)*g y^2)
      rw [hp]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hy.2.trans hR)
        (Real.rpow_nonneg hy0.le (-σ))) (sq_nonneg (g y))]
    rw [intervalIntegral.integral_const_mul] at hm
    convert hm using 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hε.2] at hy
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.rpow_neg (hε.1.trans_le hy.1).le,div_eq_mul_inv]
    ring
  have hbd : f ε^2*ε^(-σ) ≤ M^2*ε^(3-σ) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs] at hsq
    have hp : (ε^(3/2:ℝ))^2*ε^(-σ) = ε^(3-σ) := by
      rw [← Real.rpow_mul_natCast hε.1.le,← Real.rpow_add hε.1]
      congr 1; norm_num; ring
    dsimp only [f,ps,psi]
    rw [mul_pow]
    calc
      _ = ((ε^(3/2:ℝ))^2*ε^(-σ))*partialV U (bondiW D r φ a) (s,ε)^2 := by ring
      _ = ε^(3-σ)*partialV U (bondiW D r φ a) (s,ε)^2 := by rw [hp]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hε.1.le (3-σ))]
  have hm1 := mul_le_mul_of_nonneg_left hmajor (sq_nonneg (2/σ))
  have hm2 := mul_le_mul_of_nonneg_left hbd (show 0 ≤ 2/σ by positivity)
  dsimp only [psiSlice]
  dsimp only [f,g,s,U,ps] at hh hm1 hm2 ⊢
  nlinarith only [hh,hm1,hm2]

end CriticalCollapse.MgEndB
