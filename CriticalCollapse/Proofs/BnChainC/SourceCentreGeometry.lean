module

public import CriticalCollapse.Proofs.BnChainC.RadialAssembly
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181

/-- Graph node BN-21: derive the model radial map, its strict monotonicity and
range directly from the actual backward solution. The exact source
epsilon_3 estimate supplies W0<2rIn. The result includes the incoming
endpoint, the complete later-centre forward region, and the top
vertex in Gamma3; no abstract monotonicity, continuity or reach
premise for G is assumed. -/
theorem bn21_of_source_radius
    {Λ uIn c X x0 rIn μ q η κ Vflat Cc ε rBg : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < 0) (huc : uIn < c) (hcx : c < x0) (hxX : x0 < X)
    (hμ : 0 < μ) (hκ : 0 < κ) (hV : 0 < Vflat) (hC : 0 < Cc)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain uIn c X) Ω r φ)
    (hpositive : ∀ v ∈ Icc uIn X, 0 < partialV (bnc04Domain uIn c X) r (uIn,v))
    (hcentre : r (uIn,uIn)=0) (hmargin : rIn+μ ≤ r (uIn,X))
    (heps : ε ≤ κ*Vflat*|uIn|^η/(8*Cc))
    (hdiff : |r (uIn,x0)-rBg| ≤ Cc*ε*|uIn|^(q^2+2-η))
    (hgap : (κ/4)*Vflat*|uIn|^(q^2+2) ≤ rIn-rBg) :
    let G := fun v => 2*r (uIn,v)
    (0 < G c ∧ G c < G x0 ∧ G x0 < 2*rIn) ∧
      (∀ t ∈ Icc 0 (2*rIn), G c < t →
        (t,t) ∈ {p : ℝ × ℝ | G c ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ G X}) ∧
      {p : ℝ × ℝ | ∃ t ∈ Icc 0 (2*rIn), p=(t,t) ∧
          ∃ ξ ∈ Icc x0 X, G ξ=t} =
        {p : ℝ × ℝ | p.1=p.2 ∧ G x0 ≤ p.1 ∧ p.1 ≤ 2*rIn} := by
  intro G
  have huX : uIn < X := huc.trans (hcx.trans hxX)
  have hmap : MapsTo (fun v : ℝ => (uIn,v)) (Icc uIn X) (bnc04Domain uIn c X) := by
    intro v hv
    exact ⟨le_rfl,huc.le,hv.1,hv.2⟩
  have cr : ContDiffOn ℝ 1 (fun v => r (uIn,v)) (Icc uIn X) :=
    (hs.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hder (v : ℝ) (hv : v ∈ Icc uIn X) :
      derivWithin (fun w => r (uIn,w)) (Icc uIn X) v=
        partialV (bnc04Domain uIn c X) r (uIn,v) :=
    (bnc08_vertical_derivative
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hmap hv)) hmap).derivWithin
      (uniqueDiffOn_Icc huX v hv)
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc cr.continuousOn
    (fun v hv => by rw [hder v hv]; exact hpositive v hv)
  have hGmono : StrictMonoOn G (Icc uIn X) := by
    intro v hv w hw hvw
    dsimp only [G]
    linarith [hmono hv hw hvw]
  have hGcont : ContinuousOn G (Icc uIn X) := continuousOn_const.mul cr.continuousOn
  apply bn21_centre_classification huc hcx hxX hGmono hGcont
  · dsimp only [G]
    rw [hcentre,mul_zero]
  · exact bn21_source_cutoff (abs_pos.mpr hu.ne) hκ hV hC heps hdiff hgap
  · dsimp only [G]
    linarith

end CriticalCollapse.BnChainC
