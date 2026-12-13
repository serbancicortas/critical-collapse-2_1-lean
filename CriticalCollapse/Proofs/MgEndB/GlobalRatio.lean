module

public import CriticalCollapse.Proofs.MgEndB.Geometry

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgv242

/-- Geometric step of MG-MODEL-BOUNDS (MASS-GAP L747), on the literal
whole regular region D_rho0: Ω²/∂v r ≤ 2/δ. The proof integrates the
outgoing quotient (-∂u r)/(δ+|Λ|r²) from the centre. This avoids assuming
that the point belongs to a first-singularity triangle. -/
theorem model_lapse_ratio_global {k : ℕ} {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpρ : p.2 ≤ 2 * ρ₀) :
    Ω p / partialV D r p ≤ 2 / (1 - Elem.dataMass Λ R d ρ₀) := by
  let δ := 1 - Elem.dataMass Λ R d ρ₀
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hdom := hd.2.1 hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D := by
    intro t ht
    exact hd.2.2.2.1 p hp (p.1,t) ⟨hdom.1,ht.1,ht.2.trans hdom.2.2⟩ le_rfl ht.2
  have hsol := hd.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    norm_cast at hk ⊢
    omega)
  have hBr : DifferentiableOn ℝ (partialU D r) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) hr2 hsol.2.1).differentiableOn (by norm_num)
  have hr : DifferentiableOn ℝ r D := hr2.differentiableOn (by norm_num)
  have hmass : ∀ q ∈ D, q.2 ≤ 2 * ρ₀ →
      Ω q * (δ + |Λ| * r q ^ 2) ≤ -4 * partialU D r q * partialV D r q := by
    intro q hq hqρ
    have hh := ((mgReg_regularRegion hΛ hd hρ hm).2.2 q hq hqρ).2.2.2
    have hΩ := hsol.2.2.2.2.2.1 q hq
    have hh' := mul_le_mul_of_nonneg_right hh hΩ.le
    have he : hawkingMass Λ D Ω r q * Ω q =
        4 * partialU D r q * partialV D r q - Λ * r q ^ 2 * Ω q + Ω q := by
      unfold hawkingMass
      field_simp
    rw [he] at hh'
    rw [abs_of_neg hΛ]
    dsimp only [δ] at hh' ⊢
    nlinarith only [hh']
  have hden : ∀ t ∈ Icc p.1 p.2, 0 < δ + |Λ| * r (p.1,t) ^ 2 := by
    intro t ht
    positivity
  have hmono : MonotoneOn
      (fun t => partialU D r (p.1,t) / (δ + |Λ| * r (p.1,t) ^ 2)) (Icc p.1 p.2) := by
    apply mono_convex' (convex_Icc p.1 p.2)
    intro t ht
    have htD := hseg t ht
    have hdB := MassGap194.line_deriv (hBr _ htD) hseg
    have hdR := MassGap194.line_deriv (hr _ htD) hseg
    have hcomm := DoubleNull.partialU_partialV_comm hr2 hsol.2.1 htD
      (DoubleNull.mem_closure_interior_of_isDevelopment hd htD)
    have heq : partialV D (partialU D r) (p.1,t) = Λ * Ω (p.1,t) * r (p.1,t) / 2 := by
      rw [← hcomm]
      exact (BpMon4.gt08_radiusMixedEquation hd hΛ htD).1
    rw [heq] at hdB
    have hh := hdB.div (((hdR.pow 2).const_mul |Λ|).const_add δ) (hden t ht).ne'
    refine ⟨_,hh,?_⟩
    apply div_nonneg _ (sq_nonneg _)
    have hkey := hmass _ htD (ht.2.trans hpρ)
    have hrad := (hd.2.2.2.2.2.2.1 _ htD).1
    have hcoef : 0 ≤ |Λ| * r (p.1,t) / 2 := by positivity
    have hprod := mul_nonneg hcoef (show 0 ≤ -4 * partialU D r (p.1,t) * partialV D r (p.1,t) -
      Ω (p.1,t) * (δ + |Λ| * r (p.1,t) ^ 2) by linarith only [hkey])
    rw [abs_of_neg hΛ] at hprod
    rw [abs_of_neg hΛ]
    convert hprod using 1
    dsimp only [Pi.pow_apply]
    ring
  have hcentre := hseg p.1 ⟨le_rfl,hdom.2.1⟩
  have hc := BPIds2.gt04_centre_firstOrder (BPIds2.gt04_regularCentre_of_isDevelopment hd) hcentre
  have hr0 : r (p.1,p.1) = 0 := (hd.2.2.2.2.2.2.1 _ hcentre).2.mpr rfl
  have hhalf := BpMon4.gt08_dvRadiusHalf hd hΛ hcentre
  have hh := hmono ⟨le_rfl,hdom.2.1⟩ ⟨hdom.2.1,le_rfl⟩ hdom.2.1
  dsimp only at hh
  rw [hr0,hc.1] at hh
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at hh
  have hpden : 0 < δ + |Λ| * r p ^ 2 := by positivity
  have hB : -partialU D r p * δ ≤ (δ + |Λ| * r p ^ 2) / 2 := by
    have hh' := (div_le_div_iff₀ hδ hpden).mp hh
    have hh2 := mul_le_mul_of_nonneg_right hhalf hpden.le
    nlinarith only [hh',hh2]
  have hkey := hmass p hp hpρ
  have hv := ((mgReg_regularRegion hΛ hd hρ hm).2.2 p hp hpρ).1
  apply (div_le_iff₀ hv).mpr
  have hdenprod := mul_le_mul_of_nonneg_right hkey hδ.le
  have hBprod := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 4 * partialV D r p)
  have hcancel : Ω p * δ ≤ 2 * partialV D r p := by
    apply (mul_le_mul_iff_left₀ hpden).mp
    nlinarith only [hdenprod,hBprod]
  convert (le_div_iff₀ hδ).mpr hcancel using 1
  ring

end CriticalCollapse.MgEndB
