module

public import CriticalCollapse.Proofs.Mgi284.WeightedRadial
public import CriticalCollapse.Proofs.Ext.Hardy
public import CriticalCollapse.Proofs.Mgp282.H1Slice

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP`: weighted Cauchy–Schwarz
on a radial slice, with the centre value zero and only within-interval regularity.
The weighted energy is integrable because ρ<1. -/
theorem mgH1Imp_pointwise_radial {R ρ : ℝ} {g gp : ℝ → ℝ}
    (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hg : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0)
    (hgp : ContinuousOn gp (Icc 0 R))
    (hd : ∀ x ∈ Ioo 0 R, HasDerivAt g (gp x) x) :
    IntervalIntegrable (fun x => x ^ (-ρ) * gp x ^ 2) volume 0 R ∧
    ∀ b ∈ Ioc 0 R,
      g b ^ 2 ≤ (∫ x in 0..b, x ^ (-ρ) * gp x ^ 2) * (b ^ (1 + ρ) / (1 + ρ)) ∧
      |g b| * b ^ (-(1 + ρ) / 2) ≤ Real.sqrt (∫ x in 0..b, x ^ (-ρ) * gp x ^ 2) := by
  have hi := weightedRadial_integrable hR hρ1 (hgp.pow 2)
  have heq : ∀ x ∈ Ioo 0 R, gp x ^ 2 / x ^ ρ = x ^ (-ρ) * gp x ^ 2 := by
    intro x hx
    rw [Real.rpow_neg hx.1.le, div_eq_mul_inv]
    ring
  have hi' : IntervalIntegrable (fun x => gp x ^ 2 / x ^ ρ) volume 0 R := by
    apply hi.congr_uIoo
    intro x hx
    rw [uIoo_of_le hR] at hx
    exact (heq x hx).symm
  refine ⟨hi, ?_⟩
  intro b hb
  have hbnd := Ext.hardy_boundary (p := ρ) (by linarith) hg hg0 (hgp.mono Ioc_subset_Icc_self) hd hi' hb.1 hb.2
  have heJ : (∫ x in 0..b, gp x ^ 2 / x ^ ρ) = ∫ x in 0..b, x ^ (-ρ) * gp x ^ 2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hb.1.le] at hx
    exact heq x ⟨hx.1, hx.2.trans_le hb.2⟩
  rw [heJ, add_comm ρ 1] at hbnd
  refine ⟨hbnd, ?_⟩
  let J := ∫ x in 0..b, x ^ (-ρ) * gp x ^ 2
  let W := b ^ (-(1 + ρ) / 2)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hb.1.le (fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.1 _) (sq_nonneg _))
  have hW : 0 ≤ W := Real.rpow_nonneg hb.1.le _
  have hfact : W ^ 2 * b ^ (1 + ρ) = 1 := by
    dsimp only [W]
    rw [← Real.rpow_mul_natCast hb.1.le, ← Real.rpow_add hb.1]
    norm_num
  have hsq : (|g b| * W) ^ 2 ≤ J / (1 + ρ) := by
    calc
      (|g b| * W) ^ 2 = g b ^ 2 * W ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ (J * (b ^ (1 + ρ) / (1 + ρ))) * W ^ 2 := mul_le_mul_of_nonneg_right hbnd (sq_nonneg W)
      _ = J / (1 + ρ) * (W ^ 2 * b ^ (1 + ρ)) := by ring
      _ = J / (1 + ρ) := by rw [hfact, mul_one]
  have hJle : J / (1 + ρ) ≤ J := (div_le_iff₀ (by linarith : 0 < 1 + ρ)).mpr (by nlinarith)
  have hsqrt := Real.sq_sqrt hJ
  have hn := mul_nonneg (abs_nonneg (g b)) hW
  have hs := Real.sqrt_nonneg J
  change |g b| * W ≤ Real.sqrt J
  nlinarith

/-- Graph node `MG-H1-IMP`: the source weighted
pointwise estimate on an actual Bondi slice, with all radial regularity and
integrability derived from the frozen development. -/
theorem mgH1Imp_pointwise_slice {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a t b : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a))) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    ps (s,b) ^ 2 ≤ (∫ y in 0..b, y ^ (-ρ) * partialV U ps (s,y) ^ 2) * (b ^ (1 + ρ) / (1 + ρ)) ∧
    |ps (s,b)| * b ^ (-(1 + ρ) / 2) ≤
      Real.sqrt (∫ y in 0..b, y ^ (-ρ) * partialV U ps (s,y) ^ 2) := by
  dsimp only
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let s := uB D r t
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl, ha⟩ ht ⟨hy.1, hy.2.trans hb.2⟩
    exact ⟨(t,v), hp, he⟩
  have hpd : ∀ y ∈ Icc 0 b, HasDerivWithinAt (fun z => ps (s,z))
      (partialV U ps (s,y)) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (bondiPsi_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv (hsec hy)) hsec
  have hpc : ContinuousOn (fun y => ps (s,y)) (Icc 0 b) := fun y hy => (hpd y hy).continuousWithinAt
  have hprc : ContinuousOn (fun y => partialV U ps (s,y)) (Icc 0 b) :=
    (bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hp0 : ps (s,0) = 0 := by simp [ps, bondiPsi]
  have hh := mgH1Imp_pointwise_radial hb.1.le hρ hρ1 hpc hp0 hprc
    (fun y hy => (hpd y ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
  exact hh.2 b ⟨hb.1, le_rfl⟩

end CriticalCollapse.Mgi284
