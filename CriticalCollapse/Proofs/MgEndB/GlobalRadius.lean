module

public import CriticalCollapse.Proofs.MgEndB.GlobalRatio

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgv242

/-- Geometric step of MG-MODEL-BOUNDS (MASS-GAP L738, L747): the
literal source lower bound on ∂v r holds on all D_rho0. The past-set
property supplies the incoming segment from the initial cone. -/
theorem model_radius_lower_global {k : ℕ} {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpρ : p.2 ≤ 2 * ρ₀) :
    (1 / 2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 /
      (1 - Elem.dataMass Λ R d ρ₀)) ≤ partialV D r p := by
  let δ := 1 - Elem.dataMass Λ R d ρ₀
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hdom := hd.2.1 hp
  have hseg : ∀ t ∈ Icc 0 p.1, (t,p.2) ∈ D := by
    intro t ht
    exact hd.2.2.2.1 p hp (t,p.2) ⟨ht.1,ht.2.trans hdom.2.1,hdom.2.2⟩ ht.2 le_rfl
  have hR : 0 < R := hd.1
  let c := |Λ| * R / δ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsol := hd.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    norm_cast at hk ⊢
    omega)
  have hAd := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hsol.2.1).differentiableOn (by norm_num)
  have hv : ∀ t ∈ Icc 0 p.1, 0 < partialV D r (t,p.2) :=
    fun t ht => ((mgReg_regularRegion hΛ hd hρ hm).2.2 _ (hseg t ht) hpρ).1
  have hmono : MonotoneOn (fun t => Real.log (partialV D r (t,p.2)) + c * t)
      (Icc 0 p.1) := by
    apply mono_convex' (convex_Icc 0 p.1)
    intro t ht
    have htD := hseg t ht
    have hA := hv t ht
    have hder := (line_deriv_u (hAd _ htD) hseg).log hA.ne'
    have hder' := hder.add ((hasDerivWithinAt_id t (Icc 0 p.1)).const_mul c)
    refine ⟨partialU D (partialV D r) (t,p.2) / partialV D r (t,p.2) + c,
      by convert hder' using 1 <;> first | rfl | simp only [mul_one],?_⟩
    have hmix := (BpMon4.gt08_radiusMixedEquation hd hΛ htD).1
    have hratio := model_lapse_ratio_global hΛ hd hρ hm htD hpρ
    have hrad := BpMon4.gt08_radiusFlatBound hd hΛ htD
    have hrR : r (t,p.2) ≤ R := by linarith only [hrad.2,ht.1,hdom.2.2]
    have hratio0 : 0 ≤ Ω (t,p.2) / partialV D r (t,p.2) :=
      div_nonneg (hsol.2.2.2.2.2.1 _ htD).le hA.le
    have hprod : Ω (t,p.2) / partialV D r (t,p.2) * r (t,p.2) ≤ (2 / δ) * R :=
      mul_le_mul hratio hrR hrad.1 (by positivity)
    rw [hmix]
    have he : Λ * Ω (t,p.2) * r (t,p.2) / 2 / partialV D r (t,p.2) =
        -(|Λ| / 2) * (Ω (t,p.2) / partialV D r (t,p.2) * r (t,p.2)) := by
      rw [abs_of_neg hΛ]; ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hprod (div_nonneg (abs_nonneg Λ) (by norm_num : (0:ℝ) ≤ 2))
    dsimp only [c]
    have he2 : |Λ| / 2 * (2 / δ * R) = |Λ| * R / δ := by ring
    rw [he2] at hh
    linarith only [hh]
  have hlog := hmono ⟨le_rfl,hdom.1⟩ ⟨hdom.1,le_rfl⟩ hdom.1
  dsimp only at hlog
  have hv0 : partialV D r (0,p.2) = 1 / 2 :=
    Gt06b.gt06_coneRadiusDerivative hd ⟨hdom.1.trans hdom.2.1,hdom.2.2⟩
  rw [hv0,mul_zero,add_zero] at hlog
  have huR : p.1 ≤ 2 * R := hdom.2.1.trans hdom.2.2
  have hct : c * p.1 ≤ 2 * |Λ| * R ^ 2 / δ := by
    have hh := mul_le_mul_of_nonneg_left huR hc
    convert hh using 1
    dsimp only [c]
    ring
  have hl : Real.log (1/2 : ℝ) - 2 * |Λ| * R ^ 2 / δ ≤ Real.log (partialV D r p) := by
    linarith only [hlog,hct]
  have he := Real.exp_le_exp.mpr hl
  have hvp := ((mgReg_regularRegion hΛ hd hρ hm).2.2 p hp hpρ).1
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<1/2),Real.exp_log hvp] at he
  have heq : -2 * |Λ| * R ^ 2 / (1 - Elem.dataMass Λ R d ρ₀) =
      -(2 * |Λ| * R ^ 2 / δ) := by dsimp only [δ]; ring
  rw [heq,Real.exp_neg]
  simpa only [div_eq_mul_inv] using he

end CriticalCollapse.MgEndB
