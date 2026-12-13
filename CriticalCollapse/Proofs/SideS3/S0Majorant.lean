module

public import CriticalCollapse.Proofs.SideS3.S0RadialKernel

/-! # An integrable second radial majorant for GT-CT-S0
Source: L.264–268.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- The source's `C(R) σ^(-1/2) ‖g‖_{C¹}` majorant (L.267), with explicit
separate C⁰ bounds M and Mt on g and ∂t g. -/
noncomputable def s0SecondMajorant (R M Mt σ : ℝ) : ℝ :=
  (2*R*(R/2)^(-(1/2:ℝ))*Mt)*σ^(-(1/2:ℝ)) + (2/R)*radialMajorant R M σ

/-- Graph node GT-CT-S0 (L.267): the second radial majorant is integrable at σ = 0. -/
lemma intervalIntegrable_s0SecondMajorant (R M Mt a b : ℝ) :
    IntervalIntegrable (s0SecondMajorant R M Mt) volume a b := by
  exact ((intervalIntegrable_rpow' (by norm_num : -1 < -(1/2:ℝ))).const_mul _).add
    ((intervalIntegrable_radialMajorant R M a b).const_mul _)

/-- Graph node GT-CT-S0 (L.265): the original radial inner formula has the
local integrable majorant for data continuous only on the source triangle. -/
lemma abs_mul_sideWR_le_triangle {t₀ δ R r σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hp : (r,t) ∈ sideTriangle t₀ δ)
    (hR : 0 < R) (hr : r ∈ Icc (R/2) (2*R)) (hσ : σ ∈ Ioc 0 R) (hσr : σ ≤ r) :
    |σ*sideWR g r σ t| ≤ radialMajorant R (sideC0Norm t₀ δ g) σ := by
  have hδ : 0 ≤ δ := by linarith [hp.1,hp.2.1]
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hb := abs_mul_radialFormula_le (t := t) hKM hR hr
    (show σ ∈ Ioc 0 (2*R) from ⟨hσ.1,by linarith [hσ.2]⟩)
  have hconv : σ*sideWR1 K r σ t = σ*sideWR g r σ t := by
    rw [sideWR1_congr he hp ⟨hσ.1.le,hσr⟩,sideWR1_eq hσ.1 hσr g]
  change |σ*sideWR1 K r σ t| ≤ _ at hb
  rwa [hconv] at hb

/-- Graph node GT-CT-S0 (L.265–267): the weighted second radial expression
has a uniform integrable σ^(-1/2) majorant on any fixed positive radial neighbourhood.
All data hypotheses are exactly C¹ on the original closed triangle. -/
theorem gtCtS0_secondRadialMajorant {t₀ δ R r σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hR : 0 < R)
    (hr : r ∈ Icc (R/2) (2*R)) (hσ : σ ∈ Ioc 0 R) (hσr : σ ≤ r)
    (htlo : t₀+r < t) (hthi : t < t₀+δ-r) :
    |σ*innerRR g (partialV (sideTriangle t₀ δ) g) r σ t| ≤
      s0SecondMajorant R (sideC0Norm t₀ δ g) (sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g)) σ := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hr.1
  have hp : (r,t) ∈ sideTriangle t₀ δ := ⟨hr0.le,by linarith,htlo.le,hthi.le⟩
  have hδ : 0 < δ := by linarith
  let M := sideC0Norm t₀ δ g
  let Mt := sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g)
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hM : 0 ≤ M := (abs_nonneg _).trans (abs_le_sideC0Norm hg.continuousOn hp)
  have hMt : 0 ≤ Mt := (abs_nonneg _).trans (abs_le_sideC0Norm hgt hp)
  have hT := abs_sideWT_le_triangle hgt hp hσ.1 hσr
  have hκ := sideKappa_le_local hR hr.1 hσ.1
  have hκ0 : 0 ≤ sideKappa r σ := by
    unfold sideKappa
    exact mul_nonneg (by norm_num) (rpow_nonneg (mul_nonneg hr0.le hσ.1.le) _)
  have hpow : 0 ≤ σ^(-(1/2:ℝ)) := rpow_nonneg hσ.1.le _
  have hT' : |σ*sideWT (partialV (sideTriangle t₀ δ) g) r σ t| ≤
      (2*R*(R/2)^(-(1/2:ℝ))*Mt)*σ^(-(1/2:ℝ)) := by
    rw [abs_mul,abs_of_pos hσ.1]
    calc
      _ ≤ σ*(4*sideKappa r σ*Mt) := mul_le_mul_of_nonneg_left hT hσ.1.le
      _ ≤ R*(4*((1/2)*(R/2)^(-(1/2:ℝ))*σ^(-(1/2:ℝ)))*Mt) := by
        gcongr
        exact hσ.2
      _ = _ := by ring
  have hR' := abs_mul_sideWR_le_triangle hg.continuousOn hp hR hr hσ hσr
  have hmaj0 : 0 ≤ radialMajorant R M σ := by unfold radialMajorant; positivity
  have hfrac : 1/r ≤ 2/R := by
    apply (div_le_div_iff₀ hr0 hR).2
    linarith [hr.1]
  have hc : ContinuousOn (fun s => g (σ,t-s)) (Icc (-(r-σ)) (r-σ)) :=
    hg.continuousOn.comp (by fun_prop) (fun s hs => sideTriangle_cone hp ⟨hσ.1.le,hσr⟩ (abs_le.2 hs))
  have he := gtCtS0_innerFormulaResidual hσ.1 hσr hc (partialV (sideTriangle t₀ δ) g)
  rw [gtCtS0_innerTT_eq hg hp hσ.1 hσr] at he
  have heq : innerRR g (partialV (sideTriangle t₀ δ) g) r σ t =
      sideWT (partialV (sideTriangle t₀ δ) g) r σ t-sideWR g r σ t/r := by linarith
  rw [heq,mul_sub,← mul_div_assoc]
  calc
    _ ≤ |σ*sideWT (partialV (sideTriangle t₀ δ) g) r σ t| + |σ*sideWR g r σ t/r| := abs_sub _ _
    _ ≤ (2*R*(R/2)^(-(1/2:ℝ))*Mt)*σ^(-(1/2:ℝ))+(2/R)*radialMajorant R M σ := by
      apply add_le_add hT'
      rw [abs_div,abs_of_pos hr0,div_eq_mul_inv]
      calc
        _ ≤ radialMajorant R M σ * (1/r) := by simpa only [one_div] using mul_le_mul_of_nonneg_right hR' (inv_nonneg.mpr hr0.le)
        _ ≤ radialMajorant R M σ * (2/R) := mul_le_mul_of_nonneg_left hfrac hmaj0
        _ = _ := mul_comm _ _
    _ = _ := rfl

end CriticalCollapse.SideS3
