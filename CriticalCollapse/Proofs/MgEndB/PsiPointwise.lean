module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies
public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity
public import CriticalCollapse.Proofs.Mgi284.WeightedPointwise
public import CriticalCollapse.Proofs.Mgp282.StepA

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh2292 Mgp282 Mgh1o297 Mgh1290

/-- MG-PSIp#gronwall, MASS-GAP L1163: weighted Cauchy–Schwarz on an
actual Bondi slice gives the precise Ψ bound and the stated ∂rw bound.
The energy finiteness is the output of cutoff exhaustion; all field
regularity and the centre value are derived from the actual development. -/
theorem psi_pointwise_of_slice_energy {k : ℕ} {Λ R a t b σ K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hσ : 0 ≤ σ) (hK : 0 ≤ K) (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a)))
    (hi : IntervalIntegrable (fun y => y ^ (-σ) *
      partialV (bondiImage D r a) (psi (bondiImage D r a) (bondiW D r φ a)) (uB D r t,y) ^ 2)
      volume 0 (r (t,a)))
    (hE : psiSlice D r φ a σ 0 t ≤ K ^ 2) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let ps := psi U w
    ps (uB D r t,b) ^ 2 ≤ (b ^ (1+σ) / (1+σ)) * K ^ 2 ∧
    |partialV U w (uB D r t,b)| ≤ K * b ^ (-1 + σ/2) := by
  intro U w ps
  have hb0 : 0 < b := hb.1
  have hσ1 : 0 < σ+1 := by linarith only [hσ]
  let s := uB D r t
  let B := r (t,a)
  let g : ℝ → ℝ := fun y => ps (s,y)
  let gp : ℝ → ℝ := fun y => partialV U ps (s,y)
  let Uoff := BondiS210.bondiImage D r (deltaP a \ centerLine)
  let woff := BondiS210.bondiW D r φ (deltaP a \ centerLine)
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 B) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht hy
    exact ⟨(t,v),hp,he⟩
  have hsecOff : MapsTo (fun y : ℝ => (s,y)) (Ioc 0 B) Uoff := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hy.1.le,hy.2⟩
    refine ⟨(t,v),⟨hp,?_⟩,he⟩
    intro hc
    have hz := (hd.2.2.2.2.2.2.1 _ (hDp hp)).2.mpr hc
    have hy0 : y = 0 := by simpa only [chartMap,hz] using (congrArg Prod.snd he).symm
    exact hy.1.ne' hy0
  have hwrC := (fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1
  have hgC : ContinuousOn g (Icc 0 B) :=
    (((continuousOn_snd.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/2))).mul hwrC).comp
      (continuousOn_const.prodMk continuousOn_id) hsec)
  have hg0 : g 0 = 0 := by simp [g,ps,psi]
  have hreg := (mgPsiRegStepA hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)).1
  have heq : ∀ y ∈ Ioc 0 B, psi Uoff woff (s,y) = g y ∧ partialV Uoff (psi Uoff woff) (s,y) = gp y := by
    intro y hy
    have hh := bondiW_sdiff_fields hΛ hd ha hDp hv (hsecOff hy)
    exact ⟨hh.2.2.1,hh.2.2.2⟩
  have hgpC : ContinuousOn gp (Ioc 0 B) :=
    (hreg.2.2.comp (continuousOn_const.prodMk continuousOn_id) hsecOff).congr (fun y hy => (heq y hy).2.symm)
  have hgD : ∀ y ∈ Ioo 0 B, HasDerivAt g (gp y) y := by
    intro y hy
    have hh := MassGap194.line_deriv (hreg.1 _ (hsecOff ⟨hy.1,hy.2.le⟩)) hsecOff
    rw [(heq y ⟨hy.1,hy.2.le⟩).2] at hh
    have hcon := hh.congr (fun z hz => (heq z hz).1.symm) ((heq y ⟨hy.1,hy.2.le⟩).1.symm)
    exact hcon.hasDerivAt (Ioc_mem_nhds hy.1 hy.2)
  have hi' : IntervalIntegrable (fun y => gp y ^ 2 / y ^ σ) volume 0 B := by
    apply hi.congr_uIoo
    intro y hy
    rw [uIoo_of_le (hb.1.le.trans hb.2)] at hy
    change y ^ (-σ) * gp y ^ 2 = gp y ^ 2 / y ^ σ
    rw [Real.rpow_neg hy.1.le,div_eq_mul_inv]
    ring
  have hhardy := Ext.hardy_boundary (p := σ) (by linarith only [hσ]) hgC hg0 hgpC hgD hi' hb.1 hb.2
  have hJ : (∫ y in (0 : ℝ)..b, gp y ^ 2 / y ^ σ) ≤ K ^ 2 := by
    have hsub : (∫ y in (0 : ℝ)..b, gp y ^ 2 / y ^ σ) ≤ ∫ y in (0 : ℝ)..B, gp y ^ 2 / y ^ σ :=
      intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy =>
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg hy.1.le _))) hi'
    have he : (∫ y in (0 : ℝ)..B, gp y ^ 2 / y ^ σ) = psiSlice D r φ a σ 0 t := by
      apply intervalIntegral.integral_congr_uIoo
      intro y hy
      rw [uIoo_of_le (hb.1.le.trans hb.2)] at hy
      dsimp only [psiSlice]
      rw [Real.rpow_neg hy.1.le,div_eq_mul_inv]
      ring
    rw [he] at hsub
    exact hsub.trans hE
  have hW : 0 ≤ b ^ (σ+1) / (σ+1) := by positivity
  have hpsi : g b ^ 2 ≤ K ^ 2 * (b ^ (σ+1) / (σ+1)) :=
    hhardy.trans (mul_le_mul_of_nonneg_right hJ hW)
  refine ⟨by simpa only [add_comm,mul_comm] using hpsi,?_⟩
  let W := b ^ (-(1+σ)/2)
  have hfact : W ^ 2 * b ^ (σ+1) = 1 := by
    dsimp only [W]
    rw [← Real.rpow_mul_natCast hb.1.le,← Real.rpow_add hb.1]
    norm_num only [Nat.cast_ofNat]
    rw [show -(1+σ)/2*2+(σ+1) = 0 by ring,Real.rpow_zero]
  have hsq : (|g b| * W) ^ 2 ≤ K ^ 2 / (σ+1) := by
    calc
      (|g b| * W) ^ 2 = g b ^ 2 * W ^ 2 := by rw [mul_pow,sq_abs]
      _ ≤ (K ^ 2 * (b ^ (σ+1) / (σ+1))) * W ^ 2 := mul_le_mul_of_nonneg_right hpsi (sq_nonneg W)
      _ = K ^ 2 / (σ+1) * (W ^ 2 * b ^ (σ+1)) := by ring
      _ = _ := by rw [hfact,mul_one]
  have hden : K ^ 2 / (σ+1) ≤ K ^ 2 := div_le_self (sq_nonneg K) (by linarith only [hσ])
  have hscaled : |g b| * W ≤ K := by nlinarith only [hsq,hden,hK]
  have hpre : |partialV U w (s,b)| * b ^ (1 - σ/2) ≤ K := by
    have he : b ^ (3/2 : ℝ) * W = b ^ (1 - σ/2) := by
      dsimp only [W]
      rw [← Real.rpow_add hb.1]
      congr 1
      ring
    dsimp only [g,ps,psi] at hscaled
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hb.1 _)] at hscaled
    calc
      _ = |partialV U w (s,b)| * (b ^ (3/2 : ℝ) * W) := by rw [he]
      _ = b ^ (3/2 : ℝ) * |partialV U w (s,b)| * W := by ring
      _ ≤ K := hscaled
  have hpow : b ^ (1-σ/2) * b ^ (-1+σ/2) = 1 := by
    rw [← Real.rpow_add hb.1,show 1-σ/2+(-1+σ/2) = 0 by ring,Real.rpow_zero]
  have hlast := mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg hb.1.le (-1+σ/2))
  rw [mul_assoc,hpow,mul_one] at hlast
  exact hlast

end CriticalCollapse.MgEndB
