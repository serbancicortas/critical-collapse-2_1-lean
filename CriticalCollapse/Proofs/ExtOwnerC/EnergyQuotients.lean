module

public import CriticalCollapse.Proofs.ExtOwnerC.QuotientContinuity
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set Filter Topology

/-- Graph node P5IMP-DCONT, C1 incoming energy step
: if the mixed numerator divided by V
is continuous, its incoming squared energy divided by V² is continuous
on the whole compact rectangle, including V=0. -/
theorem incoming_energy_quotient_continuous {a b T : ℝ}
    (hab : a < b) (hT : 0 < T) {h : ℝ × ℝ → ℝ}
    (hq : ContinuousOn (fun p => h p/p.2) (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (∫ s in p.1..b, |s| *(h (s,p.2))^2)/p.2^2) (Icc a b ×ˢ Icc 0 T) := by
  let P := fun p : ℝ × ℝ => ((projIcc a b hab.le p.1 : ℝ),(projIcc 0 T hT.le p.2 : ℝ))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc 0 T :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc 0 T hT.le p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem hT.le hp.2)
  let Q := fun p : ℝ × ℝ => h (P p)/(P p).2
  have hQ : Continuous Q := hq.comp_continuous hP hPmem
  have hG : Continuous (fun (p : (ℝ × ℝ) × ℝ) => |p.2| *(Q (p.2,p.1.2))^2) := by
    exact continuous_snd.abs.mul ((hQ.comp (by fun_prop)).pow 2)
  have hi : Continuous (fun p : ℝ × ℝ => -(∫ s in b..p.1, |s| *(Q (s,p.2))^2)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) s => |s| *(Q (s,p.2))^2) (μ := MeasureTheory.volume)
      hG continuous_fst).neg
  apply hi.continuousOn.congr
  intro p hp
  dsimp only
  rw [← intervalIntegral.integral_symm,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hp.1.2] at hs
  dsimp only [Q]
  rw [hPeq (s,p.2) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩]
  dsimp only
  rw [div_pow,mul_div_assoc]

/-- Graph node P5IMP-DCONT, elementary boundary step in C1
: a nonnegative quotient bounded by M V
extends continuously by zero on the bottom edge. -/
theorem continuousOn_of_bottom_linear_bound {a b T M : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : ContinuousOn q ((Icc a b ×ˢ Icc 0 T) ∩ {p | p.2 ≠ 0}))
    (hzero : ∀ u ∈ Icc a b, q (u,0) = 0)
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 ≤ q p ∧ q p ≤ M*p.2) :
    ContinuousOn q (Icc a b ×ˢ Icc 0 T) := by
  intro p hp
  by_cases hp0 : p.2 = 0
  · have hq0 : q p = 0 := by simpa only [← hp0] using hzero p.1 hp.1
    rw [ContinuousWithinAt,hq0]
    apply squeeze_zero' (f := q) (g := fun x : ℝ × ℝ => M*x.2) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbound x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hbound x hx).2
    · have hh := (continuous_const.mul continuous_snd).continuousAt.tendsto
        (x := p) (f := fun x : ℝ × ℝ => M*x.2)
      simpa only [hp0,mul_zero] using hh.mono_left nhdsWithin_le_nhds
  · have hn : {x : ℝ × ℝ | x.2 ≠ 0} ∈ 𝓝 p :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp0
    exact (hq p ⟨hp,hp0⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))

end CriticalCollapse.ExtOwnerC
