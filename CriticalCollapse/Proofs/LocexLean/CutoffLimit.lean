module

public import CriticalCollapse.Proofs.LocexLean.Energy

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology
open scoped ENNReal

/-- Graph node LOCEX-E: the nonnegative integrals
on cutoffs ρ≥1/(n+1) converge monotonically to the full positive-radius integral.
The theorem allows infinite integrals and requires no hidden integrability premise. -/
theorem locexE_monotone_cutoff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (ρ : α → ℝ) (f : α → ℝ≥0∞) :
    Tendsto (fun n : ℕ => ∫⁻ q in S ∩ {q | 1/(n+1 : ℝ) ≤ ρ q}, f q ∂μ) atTop
      (𝓝 (∫⁻ q in S ∩ {q | 0 < ρ q}, f q ∂μ)) := by
  have hε : Antitone (fun n : ℕ => 1/(n+1 : ℝ)) := by
    intro m n hmn
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hmn 1
  have hS : Monotone (fun n : ℕ => S ∩ {q | 1/(n+1 : ℝ) ≤ ρ q}) := by
    intro m n hmn q hq
    exact ⟨hq.1,(hε hmn).trans hq.2⟩
  have hU : (⋃ n : ℕ, S ∩ {q | 1/(n+1 : ℝ) ≤ ρ q}) = S ∩ {q | 0 < ρ q} := by
    ext q
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro ⟨n,hq,hn⟩
      exact ⟨hq,lt_of_lt_of_le (by positivity) hn⟩
    · rintro ⟨hq,hρ⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hρ
      exact ⟨n,hq,hn.le⟩
  have he := setLIntegral_iUnion_of_directed (μ := μ) f hS.directed_le
  rw [hU] at he
  rw [he]
  exact tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set (hS hmn))

/-- Graph node LOCEX-E: passage from finite cutoff
energy inequalities to the extended nonnegative inequality, with no finiteness
assumption on either limiting bulk integral. These are internal limit inputs. -/
theorem locexE_cutoff_limit {E E₀ : ℝ} {Ebottom : ℕ → ℝ}
    {B L R F : ℝ≥0∞} {Bn Ln Rn Fn : ℕ → ℝ≥0∞}
    (hE : Tendsto Ebottom atTop (𝓝 E₀))
    (hB : Tendsto Bn atTop (𝓝 B)) (hL : Tendsto Ln atTop (𝓝 L))
    (hR : Tendsto Rn atTop (𝓝 R)) (hF : Tendsto Fn atTop (𝓝 F))
    (hcut : ∀ᶠ n in atTop,
      ENNReal.ofReal E+Bn n+Ln n+Rn n ≤ ENNReal.ofReal (Ebottom n)+Fn n) :
    ENNReal.ofReal E+B+L+R ≤ ENNReal.ofReal E₀+F := by
  apply le_of_tendsto_of_tendsto (((tendsto_const_nhds.add hB).add hL).add hR)
    ((ENNReal.continuous_ofReal.tendsto E₀ |>.comp hE).add hF)
  exact hcut

end CriticalCollapse.LocexLean
