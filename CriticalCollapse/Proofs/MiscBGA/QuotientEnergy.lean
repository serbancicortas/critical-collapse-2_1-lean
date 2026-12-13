module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic helper for Graph node GT-CONT-N52:
the normalized V-energy has the jointly continuous extension
V times the integral of t^2 q(u,tV)^2. The explicit leading V is retained,
and the value on the entire V=0 edge, including its corners, is zero. -/
theorem gtContN52_jointEnergy {f q : ℝ × ℝ → ℝ} {a b V0 : ℝ}
    (hq : Continuous q)
    (hrel : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, f p=p.2*q p) :
    ∃ E : ℝ × ℝ → ℝ, Continuous E ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 →
        E p=(∫ t in (0:ℝ)..p.2, (f (p.1,t))^2)/p.2^2) ∧
      (∀ u : ℝ, E (u,0)=0) := by
  let E := fun p : ℝ × ℝ => p.2*∫ t in (0:ℝ)..1, t^2*(q (p.1,t*p.2))^2
  have hEi : Continuous (fun p : ℝ × ℝ => ∫ t in (0:ℝ)..1, t^2*(q (p.1,t*p.2))^2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ => fun t : ℝ => t^2*(q (p.1,t*p.2))^2) (by fun_prop) 0 1
  refine ⟨E,continuous_snd.mul hEi,?_,?_⟩
  · intro p hp hV
    have heq : (∫ t in (0:ℝ)..1, (f (p.1,t*p.2))^2) =
        p.2^2*(∫ t in (0:ℝ)..1, t^2*(q (p.1,t*p.2))^2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [hrel (p.1,t*p.2) ⟨hp.1,⟨mul_nonneg ht.1 hV.le,
        (mul_le_mul_of_nonneg_right ht.2 hV.le).trans (by simpa using hp.2.2)⟩⟩]
      ring
    have hscale := intervalIntegral.smul_integral_comp_mul_right
      (a := (0:ℝ)) (b := (1:ℝ)) (fun t => (f (p.1,t))^2) p.2
    simp only [smul_eq_mul,zero_mul,one_mul] at hscale
    rw [heq] at hscale
    rw [← hscale]
    dsimp only [E]
    field_simp
  · intro u
    dsimp only [E]
    exact zero_mul _

/-- Analytic helper for Graph node GT-CONT-N52:
integrating a jointly continuous energy extension in u against |u|^-1
preserves joint continuity on a closed negative-u rectangle. This handles
the second, double-integral term in Q4 without discarding the corner. -/
theorem gtContN52_jointIntegratedEnergy {E : ℝ × ℝ → ℝ} {a b V0 : ℝ}
    (_hab : a ≤ b) (hb : b < 0) (hE : Continuous E)
    (hE0 : ∀ u : ℝ, E (u,0)=0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0,
        H p=∫ u in p.1..b, |u|⁻¹*E (u,p.2)) ∧
      (∀ u : ℝ, H (u,0)=0) := by
  let clip := fun u : ℝ => min b (max a u)
  have hc : Continuous clip := by dsimp [clip]; fun_prop
  have hcn : ∀ u, clip u ≠ 0 := by
    intro u
    exact (lt_of_le_of_lt (min_le_left _ _) hb).ne
  let w := fun u => |clip u|⁻¹
  have hw : Continuous w := hc.abs.inv₀ (fun u => abs_ne_zero.mpr (hcn u))
  let H := fun p : ℝ × ℝ => -(∫ u in b..p.1, w u*E (u,p.2))
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := b) (f := fun V : ℝ => fun u : ℝ => w u*E (u,V)) (by fun_prop)
  have hH : Continuous H := (hprim.comp (continuous_snd.prodMk continuous_fst)).neg
  refine ⟨H,hH,?_,?_⟩
  · intro p hp
    change -(∫ u in b..p.1, w u*E (u,p.2))=_
    rw [← intervalIntegral.integral_symm]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hp.1.2] at hu
    have hau : a ≤ u := hp.1.1.trans hu.1
    simp only [w,clip,max_eq_right hau,min_eq_right hu.2]
  · intro u
    change -(∫ s in b..u, w s*E (s,0))=0
    simp only [hE0,mul_zero,intervalIntegral.integral_zero,neg_zero]

end CriticalCollapse.MiscBGA
