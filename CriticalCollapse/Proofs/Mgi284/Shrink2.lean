module

public import CriticalCollapse.Proofs.Ms237.Shrink

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology Mg155

/-- Graph node `MG-H2#shrink-2`:
the numerical consequence of S2 at the fixed source weight ρ=1/100. -/
theorem mgH2Shrink2_numerics {Λ δ A At rstar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 < A) (hAt : 0 < At) (hr : 0 ≤ rstar)
    (hS2 : rstar ≤ δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2)) :
    (|Λ| * (A + At + 1) ^ 2 / (δ * Real.sqrt (1 / 100 : ℝ))) * rstar ≤
      δ * Real.sqrt (1 / 100 : ℝ) / 2000 ∧
    δ * Real.sqrt (1 / 100 : ℝ) / 2000 ≤ 1 / 2000 := by
  have hs : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by norm_num
  rw [hs]
  have hC : 0 < (A + At + 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hL := abs_nonneg Λ
  have hmul := (le_div_iff₀ (by positivity : 0 < 2000 * (1 + |Λ|) * (A + At + 1) ^ 2)).mp hS2
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < δ * (1 / 10 : ℝ))).mpr
    nlinarith [mul_nonneg hr hC.le]
  · linarith

/-- Graph node `MG-H2#shrink-2`, parameter choice:
after u₀⁽¹⁾ and A,Ã are fixed, S2 holds on an entire final interval of initial cones;
the source W r* bound holds there. This is the geometric/numerical part of the
node; persistence of the scalar estimates is a separate restriction step. -/
theorem mgH2Shrink2_choice {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u01 δ A At : ℝ} (hu01 : u01 ∈ Ico 0 a)
    (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀) (hA : 0 < A) (hAt : 0 < At) :
    ∃ u2 ∈ Ico u01 a, ∀ u0 ∈ Ico u2 a,
      r (u0,a) ≤ δ ^ 2 * (1 / 100 : ℝ) /
        (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) ∧
      (|Λ| * (A + At + 1) ^ 2 / (δ * Real.sqrt (1 / 100 : ℝ))) * r (u0,a) ≤
        δ * Real.sqrt (1 / 100 : ℝ) / 2000 ∧
      δ * Real.sqrt (1 / 100 : ℝ) / 2000 ≤ 1 / 2000 := by
  have hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
  have hreg := mgReg_regularRegion hΛ hd hρ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hpos : 0 < δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) := by positivity
  have hev : ∀ᶠ u in 𝓝[<] a, r (u,a) < δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) :=
    hc.2.2.2.2.2.2.eventually (gt_mem_nhds hpos)
  obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have hla : l < a := hl
  refine ⟨max u01 ((l + a) / 2), ⟨le_max_left _ _, max_lt hu01.2 (by linarith)⟩, ?_⟩
  intro u0 hu0
  have hu0' : u0 ∈ Ico 0 a := ⟨hu01.1.trans ((le_max_left _ _).trans hu0.1), hu0.2⟩
  have hlt : r (u0,a) < δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) :=
    hls ⟨by linarith [le_max_right u01 ((l + a) / 2), hu0.1], hu0.2⟩
  have hS2 := le_of_lt hlt
  have hp : (u0,a) ∈ D := (hc.2.2.2.1 (mem_deltaP_iff.mpr ⟨hu0'.1, hu0'.2.le, le_rfl, hu0'.2⟩)).1
  have hr := (hd.2.2.2.2.2.2.1 (u0,a) hp).1
  exact ⟨hS2, mgH2Shrink2_numerics hδ0 hδ1 hA hAt hr hS2⟩

end CriticalCollapse.Mgi284
