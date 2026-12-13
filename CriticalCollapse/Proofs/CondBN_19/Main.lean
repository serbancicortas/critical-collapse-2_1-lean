module

public import CriticalCollapse.Proofs.FrontierBNC.Convergence
public import CriticalCollapse.Proofs.Skel.BN_DEF
public import CriticalCollapse.Proofs.Skel.BN_19
public import CriticalCollapse.Proofs.Skel.BNC_07

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- At an interior parameter, a convergent sequence eventually lies in the compact
parameter window for BNC-07. The BN-19 premises supply the window bounds and
compact jet convergence for its tail. The fixed interface retains BN-DEF. -/
theorem BN_19_of_skel (h_BN_DEF : CriticalCollapse.Skel.BN_DEF)
    (h_BNC_07 : CriticalCollapse.Skel.BNC_07) : CriticalCollapse.Skel.BN_19 := by
  intro n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg κ κ₁ VSharp rIn hrIn
    εFam hεFam K Ω r φ T X D d hWindow hCompact ε₀ hε₀
  obtain ⟨μ, hμ, C, hC, hBounds⟩ := hWindow ε₀ hε₀
  have hInterior : Icc (ε₀ / 2) ((ε₀ + εFam) / 2) ∈ 𝓝 ε₀ :=
    Icc_mem_nhds (by linarith [hε₀.1]) (by linarith [hε₀.2])
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro εk hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hInterior)
  apply (tendsto_add_atTop_iff_nat N).mp
  let tail := fun k : ℕ => εk (k + N)
  have hTailMem (k : ℕ) : tail k ∈ Icc (ε₀ / 2) ((ε₀ + εFam) / 2) :=
    hN (k + N) (Nat.le_add_left N k)
  have hTailLim : Tendsto tail atTop (𝓝 ε₀) :=
    hlim.comp (tendsto_add_atTop_nat N)
  obtain ⟨_, _, _, _, _, _, _, hData⟩ :=
    h_BNC_07 Λ uIn rIn hrIn εFam hεFam ε₀ hε₀ X Ω r φ μ hμ C hC hBounds
      tail hTailMem hTailLim (hCompact ε₀ hε₀ tail hTailMem hTailLim)
  exact hData

end CriticalCollapse.Cond
