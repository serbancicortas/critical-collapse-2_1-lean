module

public import CriticalCollapse.Proofs.Prio7.BackgroundGeometryJets

@[expose] public section
namespace CriticalCollapse.Prio7
open Set NCData GammaCe Ri211

/-- Graph node RR-63-DC2 (RR-63D-C2, section 0.1, S and S-prime):
both intrinsic radius weights are at most one on the actual z-1 background.
The landed compact-parameter cutoff and radius upper bound supply every
smallness premise; no intrinsic weight inequality is assumed. The cutoff
precedes the cone, parameter and fields and depends only on n and Lambda. -/
theorem rr63Dc2_intrinsicBackgroundWeights {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, U ≤ 1 ∧
    ∀ c uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn < 0 → |uIn| ≤ U →
    ∀ O r phi : ℝ × ℝ → ℝ,
    let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
    IsDoubleNullSolution 3 L D O r phi →
    HasCenterData D (phiCenterLog c) O r phi →
    ∀ p ∈ D,
      (r p)^2*|p.1/p.2|^(c^2) ≤ 1 ∧
      r p*|p.1| *|p.1/p.2|^(c^2) ≤ 1 := by
  obtain ⟨C0,hC0,U0,hU0,hU01,H0⟩ := Ria279.rr63aU_cutoff7 hn hL
  obtain ⟨B,hB,UG,hUG,hUG1,HG⟩ := rr63Dc2_backgroundGeometryJets hn hL
  let U := min U0 UG
  refine ⟨U,lt_min hU0 hUG,(min_le_left _ _).trans hU01,?_⟩
  intro c uIn hc hu hcut O r phi D hs hd p hp
  have hparam := RrChainB.rr63Dc2I2_backgroundParameter (Λ := L) hn hc
  have hsmall := (H0 (c^2,curveCoeffEps c L 0/4) hparam).2.2.2.2
    |uIn| (abs_nonneg _) (hcut.trans (min_le_left _ _))
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hcR := RrChainA.rrP_sourceParameterBounds hn hc
  have hsmall' : C0*epsilonK (c^2) (curveCoeffEps c L 0/4) uIn ≤ 1/64 := hsmall
  have hw := riaEs_region_small (sq_nonneg c) hcR.2 hK
    (show 0 ≤ C0 by linarith only [hC0]) hu hsmall' hp
  rw [← abs_div] at hw
  have hweight : |p.1|^2*|p.1/p.2|^(c^2) ≤ 1 := by
    have hx : 0 ≤ |p.1|^2*|p.1/p.2|^(c^2) := by positivity
    nlinarith only [hw,hC0,hx]
  have hg := HG c uIn hc hu (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
  have hr0 := hg.1
  have hrU := hg.2.1
  constructor
  · calc
      _ ≤ |p.1|^2*|p.1/p.2|^(c^2) := by gcongr
      _ ≤ 1 := hweight
  · calc
      _ ≤ |p.1| *|p.1| *|p.1/p.2|^(c^2) := by gcongr
      _ = |p.1|^2*|p.1/p.2|^(c^2) := by ring
      _ ≤ 1 := hweight

end CriticalCollapse.Prio7
