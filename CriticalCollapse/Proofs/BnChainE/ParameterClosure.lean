module

public import CriticalCollapse.Proofs.BnChainE.Routes

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-THMp, local sequence-to-parameter closure
( C-5).
Whole-sequence data convergence on any compact parameter interval
containing epsilon0 in its interior gives the full parameter limit
on the explicit epsilon1 family interval. The finite prefix of a
sequence is handled internally; no all-index neighborhood premise
is imposed on sequences from the parameter filter. -/
theorem bndThmp_parameter_closure
    {εa εb ε₀ ε₁ R : ℝ} {d : ℝ → ℝ → ℝ}
    (hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (hsequence : ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) →
      Tendsto εn atTop (𝓝 ε₀) →
        Tendsto (fun n => YClass.ckNorm 2 R (d (εn n)-d ε₀)) atTop (𝓝 0)) :
    Tendsto (fun ε => YClass.ckNorm 2 R (d ε-d ε₀))
      (𝓝[Ioo 0 ε₁] ε₀) (𝓝 0) := by
  have hfull : Tendsto (fun ε => YClass.ckNorm 2 R (d ε-d ε₀)) (𝓝 ε₀) (𝓝 0) := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro εn hn
    have hlate : ∀ᶠ n in atTop, εn n ∈ Icc εa εb :=
      hn.eventually (Icc_mem_nhds hε₀.1 hε₀.2)
    let en := fun n => if εn n ∈ Icc εa εb then εn n else ε₀
    have hmem (n : ℕ) : en n ∈ Icc εa εb := by
      dsimp [en]
      split_ifs with h
      · exact h
      · exact ⟨hε₀.1.le,hε₀.2.le⟩
    have he : en =ᶠ[atTop] εn := hlate.mono (fun n hn => ite_eq_left hn)
    have hlim : Tendsto en atTop (𝓝 ε₀) := hn.congr' he.symm
    exact (hsequence en hmem hlim).congr' (he.mono (fun _ h => by simp only [h,Function.comp_apply]))
  exact hfull.mono_left inf_le_left

end CriticalCollapse.BnChainE
