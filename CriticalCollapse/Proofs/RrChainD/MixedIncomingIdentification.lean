module

public import CriticalCollapse.Proofs.RrChainC.StripMixedChart

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Geom LocRi191 Rrx294 DoubleNull

/-- STRIP2-CLOSE §§2.1–2.3. The incoming radius, the two tangential
derivatives, and the ratio of lapse to outgoing radius derivative
identify directly on the covered past in the physical chart. -/
theorem strip2G_mixedIncomingIdentification {Λ uIn t X VC : ℝ}
    {ξ ξi a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a Ωd rd φd)
    (hu : uIn < t) (hVC : VC < 0) (hSeam : t < ξ VC) (hTop : ξ 0 ≤ X)
    (hξ : IsIncrDiffeoOn 4 ξ ξi (Icc VC 0) (Icc (ξ VC) (ξ 0))) :
    let map := fun p : ℝ × ℝ => (p.1,ξ p.2)
    let S := strip2 uIn t VC ∩ map ⁻¹' d.domain
    let Ω := fun p : ℝ × ℝ => d.lapse (map p)*derivWithin ξ (Icc VC 0) p.2
    let r := d.radius ∘ map
    let φ := d.scalar ∘ map
    ∀ u, (u,VC) ∈ S →
      r (u,VC) = d.radius (u,ξ VC) ∧
      partialU S r (u,VC) = partialU d.domain d.radius (u,ξ VC) ∧
      partialU S φ (u,VC) = partialU d.domain d.scalar (u,ξ VC) ∧
      Ω (u,VC)/partialV S r (u,VC) = Model2.renormLapse d.domain d.lapse d.radius (u,ξ VC) := by
  intro map S Ω r φ u hp
  have hChart := RrChainC.strip2B_mixedChart d hu hVC hSeam hTop hξ
  have hr := hChart.2.2.2.2.2 d.radius
    (d.solution.2.2.2.1.differentiableOn (by norm_num)) (u,VC) hp
  have hφ := hChart.2.2.2.2.2 d.scalar
    (d.solution.2.2.2.2.1.differentiableOn (by norm_num)) (u,VC) hp
  have hJ := hξ.derivWithin_pos (by norm_num) (left_mem_Icc.mpr hVC.le)
  refine ⟨rfl,hr.1,hφ.1,?_⟩
  change d.lapse (u,ξ VC)*derivWithin ξ (Icc VC 0) VC / partialV S r (u,VC) = _
  rw [hr.2,Model2.renormLapse,mul_comm (d.lapse (u,ξ VC))]
  exact mul_div_mul_left _ _ hJ.ne'

end CriticalCollapse.RrChainD
