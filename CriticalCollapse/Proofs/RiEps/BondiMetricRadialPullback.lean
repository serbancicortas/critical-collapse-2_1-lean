module

public import CriticalCollapse.Proofs.RiEps.BondiRadialInverseWeights

@[expose] public section
namespace CriticalCollapse.RiEps

/-- RIE-BCU: weaken the radial Bondi weight and recover all three
outgoing null jets with one uniform inverse-conversion constant. -/
theorem bcl_inverseUniform {p h j a b d R F w W V : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hV : 0 < V) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hw : w ≤ W) (hW : 0 ≤ W)
    (hh : |h| ≤ R/V) (hj : |j| ≤ R/V^2)
    (ha : |a/p| ≤ F*w/V)
    (hb : |b/p^2-h*a/p^3| ≤ F*w/V^2)
    (hd : |d/p^3-3*h*b/p^4-j*a/p^4+3*h^2*a/p^5| ≤ F*w/V^3) :
    |a| ≤ ((1+4*R)*F)*W/V ∧
    |b| ≤ ((1+4*R)*F)*W/V^2 ∧
    |d| ≤ ((1+4*R)*F)*W/V^3 := by
  have H := bcl_inverseWeighted_algebra (w := W) hp hp1 hV hR hh hj
    (ha.trans (by gcongr)) (hb.trans (by gcongr)) (hd.trans (by gcongr))
  have h1 : F ≤ (1+4*R)*F := by nlinarith only [mul_nonneg hR hF]
  have h2 : (1+R)*F ≤ (1+4*R)*F := by nlinarith only [mul_nonneg hR hF]
  exact ⟨H.1.trans (by gcongr), H.2.1.trans (by gcongr), H.2.2⟩

/-- RIE-BCU: the extra factor U in gammabar's sharp radial weight
can be absorbed in the V-normalization of the three outgoing jets. -/
theorem bcl_inverseBarUniform {p h j a b d R F w W U V : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hV : 0 < V) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hU : 0 ≤ U) (hU1 : U ≤ 1) (hV1 : V ≤ 1)
    (hw : w ≤ W) (hW : 0 ≤ W)
    (hh : |h| ≤ R/V) (hj : |j| ≤ R/V^2)
    (ha : |a/p| ≤ F*w*U)
    (hb : |b/p^2-h*a/p^3| ≤ F*w*U/V)
    (hd : |d/p^3-3*h*b/p^4-j*a/p^4+3*h^2*a/p^5| ≤ F*w*U/V^2) :
    |a| ≤ ((1+4*R)*F)*W/V ∧
    |b| ≤ ((1+4*R)*F)*W/V^2 ∧
    |d| ≤ ((1+4*R)*F)*W/V^3 := by
  have hscale : w*U*V ≤ W := by
    calc
      _ ≤ W*1*1 := by
        exact mul_le_mul (mul_le_mul hw hU1 hU hW) hV1 hV.le (by positivity)
      _ = _ := by ring
  exact bcl_inverseUniform hp hp1 hV hR hF hscale hW hh hj
    (ha.trans_eq (by field_simp)) (hb.trans_eq (by field_simp <;> ring))
    (hd.trans_eq (by field_simp <;> ring))

end CriticalCollapse.RiEps
