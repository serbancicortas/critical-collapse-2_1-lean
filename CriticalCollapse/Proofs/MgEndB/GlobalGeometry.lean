module

public import CriticalCollapse.Proofs.MgEndB.GlobalRadius

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgv242

/-- Geometric clauses of MG-MODEL-BOUNDS (MASS-GAP L738–741), on
all D_rho0, with the exact source cv. The source Bondi time coefficient
uB'=2∂v r(u,u) is expressed as bondiC, also at endpoints. -/
theorem model_geometry_global {k : ℕ} {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1) :
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 / δ)
    ∀ p ∈ D, p.2 ≤ 2 * ρ₀ →
      cv ≤ partialV D r p ∧ partialV D r p ≤ 1/2 ∧
      2 * cv ≤ bondiC D r p ∧ bondiC D r p ≤ 1 ∧
      4 * cv ^ 2 ≤ Ω p ∧ Ω p ≤ 1/δ ∧
      cv ≤ -partialU D r p ∧ -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2 := by
  intro δ cv p hp hpρ
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hcv : 0 < cv := by dsimp only [cv]; positivity
  have hdom := hd.2.1 hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D := by
    intro t ht
    exact hd.2.2.2.1 p hp (p.1,t) ⟨hdom.1,ht.1,ht.2.trans hdom.2.2⟩ le_rfl ht.2
  have hp0 := hseg p.1 ⟨le_rfl,hdom.2.1⟩
  have hp0ρ : p.1 ≤ 2 * ρ₀ := hdom.2.1.trans hpρ
  have hc := BPIds2.gt04_centre_firstOrder (BPIds2.gt04_regularCentre_of_isDevelopment hd) hp0
  have hr0 : r (p.1,p.1) = 0 := (hd.2.2.2.2.2.2.1 _ hp0).2.mpr rfl
  have hAlo := model_radius_lower_global hΛ hd hρ hm hp hpρ
  have hAhi := BpMon4.gt08_dvRadiusHalf hd hΛ hp
  have hClo := model_radius_lower_global hΛ hd hρ hm hp0 hp0ρ
  have hChi := BpMon4.gt08_dvRadiusHalf hd hΛ hp0
  change cv ≤ partialV D r p at hAlo
  change cv ≤ partialV D r (p.1,p.1) at hClo
  change partialV D r p ≤ 1/2 at hAhi
  have hsol := hd.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    norm_cast at hk ⊢
    omega)
  have hr := hr2.differentiableOn (by norm_num)
  have hBd := (DoubleNull.contDiffOn_partialU (n := 1) hr2 hsol.2.1).differentiableOn (by norm_num)
  have hAd := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hsol.2.1).differentiableOn (by norm_num)
  have hOd : DifferentiableOn ℝ Ω D := hsol.2.2.1.differentiableOn (by
    have hk := hsol.1
    norm_cast at hk ⊢
    omega)
  have hOlo : 4 * cv ^ 2 ≤ Ω p := by
    let f : ℝ × ℝ → ℝ := fun q => (Ω q)⁻¹ * partialV D r q
    have hfd : DifferentiableOn ℝ f D := fun q hq =>
      ((hOd q hq).inv (hsol.2.2.2.2.2.1 q hq).ne').mul (hAd q hq)
    have hmono : MonotoneOn (fun t => -f (p.1,t)) (Icc p.1 p.2) := by
      apply mono_convex' (convex_Icc p.1 p.2)
      intro t ht
      have hdF := (MassGap194.line_deriv (hfd _ (hseg t ht)) hseg).neg
      refine ⟨_,hdF,?_⟩
      have he := (hsol.2.2.2.2.2.2 _ (hseg t ht)).2.2.2.2
      change partialV D f (p.1,t) = _ at he
      rw [he]
      simp only [neg_neg]
      have hΩ := (hsol.2.2.2.2.2.1 _ (hseg t ht)).le
      have hrad := (hd.2.2.2.2.2.2.1 _ (hseg t ht)).1
      positivity
    have hh := hmono ⟨le_rfl,hdom.2.1⟩ ⟨hdom.2.1,le_rfl⟩ hdom.2.1
    dsimp only [f] at hh
    rw [hc.2.2.1] at hh
    have hOp := hsol.2.2.2.2.2.1 p hp
    have hCpos := hc.2.1
    have he : (4 * partialV D r (p.1,p.1) ^ 2)⁻¹ * partialV D r (p.1,p.1) =
        (4 * partialV D r (p.1,p.1))⁻¹ := by field_simp [hCpos.ne']
    rw [he] at hh
    have hquot : partialV D r p / Ω p ≤ 1 / (4 * partialV D r (p.1,p.1)) := by
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using (neg_le_neg_iff.mp hh)
    have hmul := (div_le_div_iff₀ hOp (by positivity : 0 < 4 * partialV D r (p.1,p.1))).mp hquot
    have hlo' : cv ^ 2 ≤ partialV D r p * partialV D r (p.1,p.1) := by
      simpa only [pow_two] using mul_le_mul hAlo hClo hcv.le (hcv.le.trans hAlo)
    nlinarith only [hmul,hlo']
  have hOhi : Ω p ≤ 1 / δ := by
    have hh := (div_le_iff₀ ((mgReg_regularRegion hΛ hd hρ hm).2.2 p hp hpρ).1).mp
      (model_lapse_ratio_global hΛ hd hρ hm hp hpρ)
    have hm' := mul_le_mul_of_nonneg_left hAhi (by positivity : 0 ≤ 2 / δ)
    have he : (2 / δ) * (1/2 : ℝ) = 1 / δ := by ring
    rw [he] at hm'
    exact hh.trans hm'
  have hBbounds : -partialU D r (p.1,p.1) ≤ -partialU D r p ∧
      -partialU D r p ≤ 1/2 + |Λ| * r p ^ 2 / (2 * δ) := by
    have hder : ∀ t ∈ Icc p.1 p.2,
        HasDerivWithinAt (fun s => -partialU D r (p.1,s))
          (|Λ| * Ω (p.1,t) * r (p.1,t) / 2) (Icc p.1 p.2) t := by
      intro t ht
      have he := DoubleNull.partialU_partialV_comm hr2 hsol.2.1 (hseg t ht)
        (DoubleNull.mem_closure_interior_of_isDevelopment hd (hseg t ht))
      have hh := (MassGap194.line_deriv (hBd _ (hseg t ht)) hseg).neg
      rw [← he,(BpMon4.gt08_radiusMixedEquation hd hΛ (hseg t ht)).1] at hh
      convert hh using 1
      rw [abs_of_neg hΛ]; ring
    have hmono := mono_convex (convex_Icc p.1 p.2) hder (by
      intro t ht
      have hO := (hsol.2.2.2.2.2.1 _ (hseg t ht)).le
      have hrad := (hd.2.2.2.2.2.2.1 _ (hseg t ht)).1
      positivity)
    refine ⟨hmono ⟨le_rfl,hdom.2.1⟩ ⟨hdom.2.1,le_rfl⟩ hdom.2.1,?_⟩
    have hm2 : MonotoneOn (fun t => partialU D r (p.1,t) + |Λ| * r (p.1,t) ^ 2 / (2 * δ))
        (Icc p.1 p.2) := by
      apply mono_convex' (convex_Icc p.1 p.2)
      intro t ht
      have htD := hseg t ht
      have hbpos : HasDerivWithinAt (fun s => partialU D r (p.1,s))
          (-(|Λ| * Ω (p.1,t) * r (p.1,t) / 2)) (Icc p.1 p.2) t :=
        ((hder t ht).neg).congr (fun _ _ => by simp) (by simp)
      have hh := hbpos.add
        ((((MassGap194.line_deriv (hr _ htD) hseg).pow 2).const_mul |Λ|).div_const (2 * δ))
      refine ⟨_,hh,?_⟩
      have hratio := (div_le_iff₀ ((mgReg_regularRegion hΛ hd hρ hm).2.2 _ htD (ht.2.trans hpρ)).1).mp
        (model_lapse_ratio_global hΛ hd hρ hm htD (ht.2.trans hpρ))
      have hr0' := (hd.2.2.2.2.2.2.1 _ htD).1
      have hp' := mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ |Λ| * r (p.1,t) / 2)
      norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      have he : |Λ| * (2 * r (p.1,t) * partialV D r (p.1,t)) / (2 * δ) =
          (2 / δ * partialV D r (p.1,t)) * (|Λ| * r (p.1,t) / 2) := by ring
      rw [he]
      nlinarith only [hp']
    have hh := hm2 ⟨le_rfl,hdom.2.1⟩ ⟨hdom.2.1,le_rfl⟩ hdom.2.1
    dsimp only at hh
    rw [hr0,hc.1] at hh
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_div,add_zero] at hh
    linarith only [hh,hChi]
  have hflat := BpMon4.gt08_radiusFlatBound hd hΛ hp
  have hrR : r p ≤ R := by linarith only [hflat.2,hdom.1,hdom.2.2]
  have hBhi : -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hflat.1 hrR 2)
      (by positivity : 0 ≤ |Λ| / (2 * δ))
    calc
      -partialU D r p ≤ 1/2 + |Λ| * r p ^ 2 / (2 * δ) := hBbounds.2
      _ = 1/2 + |Λ| / (2 * δ) * r p ^ 2 := by ring
      _ ≤ 1/2 + |Λ| / (2 * δ) * R ^ 2 := by linarith only [hh]
      _ = _ := by ring
  have hBlo : cv ≤ -partialU D r p := by
    rw [hc.1,neg_neg] at hBbounds
    exact hClo.trans hBbounds.1
  refine ⟨hAlo,hAhi,?_,?_,hOlo,hOhi,hBlo,hBhi⟩
  · dsimp only [bondiC]; linarith only [hClo]
  · dsimp only [bondiC]; linarith only [hChi]

end CriticalCollapse.MgEndB
