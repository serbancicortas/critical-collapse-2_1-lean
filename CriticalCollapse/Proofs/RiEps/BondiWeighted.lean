module

public import CriticalCollapse.Proofs.RiEps.Bondi

@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, Corollary BC): explicit weighted
BCL constants for radial orders one, two and three. Radius jets of weight
V^-1 and V^-2 preserve the scalar weight and the total radial order. -/
theorem bcl_weighted_algebra {p h j a b d R M w V : ℝ}
    (hp : 1/4 ≤ p) (hV : 0 < V) (hR : 0 ≤ R) (_hM : 0 ≤ M) (_hw : 0 ≤ w)
    (hh : |h| ≤ R/V) (hj : |j| ≤ R/V^2)
    (ha : |a| ≤ M*w/V) (hb : |b| ≤ M*w/V^2) (hd : |d| ≤ M*w/V^3) :
    |a/p| ≤ 4*M*w/V ∧
    |b/p^2-h*a/p^3| ≤ (16+64*R)*M*w/V^2 ∧
    |d/p^3-3*h*b/p^4-j*a/p^4+3*h^2*a/p^5| ≤
      (64+1024*R+3072*R^2)*M*w/V^3 := by
  have hBCL := bcl_algebra (a := a) (b := b) (d := d) (h := h) (j := j) hp
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 4*|a| := hBCL.1
      _ ≤ 4*(M*w/V) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 16*|b|+64*|h| *|a| := hBCL.2.1
      _ ≤ 16*(M*w/V^2)+64*(R/V)*(M*w/V) := by gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ 64*|d|+768*|h| *|b|+256*|j| *|a|+3072*|h|^2*|a| := hBCL.2.2
      _ ≤ 64*(M*w/V^3)+768*(R/V)*(M*w/V^2)+256*(R/V^2)*(M*w/V)+
          3072*(R/V)^2*(M*w/V) := by gcongr
      _ = _ := by field_simp; ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2, Corollary BC): weighted BCL
for the genuine within-interval derivatives of a Bondi field on the radial
image. This auxiliary theorem applies to the scalar one-n representative
as well as to the three radial fields. -/
theorem bcl_weighted_onIntervals {f r : ℝ → ℝ} {I J : Set ℝ} {v : ℝ}
    (hf : ContDiffWithinAt ℝ 3 f J (r v)) (hr : ContDiffWithinAt ℝ 3 r I v)
    (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hv : v ∈ I) (hmap : MapsTo r I J) (hp : 1/4 ≤ derivWithin r I v)
    {R M w V : ℝ} (hV : 0 < V) (hR : 0 ≤ R) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ R/V)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ R/V^2)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ M*w/V)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ M*w/V^2)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ M*w/V^3) :
    |derivWithin f J (r v)| ≤ 4*M*w/V ∧
    |iteratedDerivWithin 2 f J (r v)| ≤ (16+64*R)*M*w/V^2 ∧
    |iteratedDerivWithin 3 f J (r v)| ≤
      (64+1024*R+3072*R^2)*M*w/V^3 := by
  have hp0 : derivWithin r I v ≠ 0 := ne_of_gt (by linarith)
  have h1 := BondiConv2.radialFirst (hf.differentiableWithinAt (by norm_num))
    (hr.differentiableWithinAt (by norm_num)) hmap hp0
  have h2 := BondiConv2.radialSecond (hf.of_le (by norm_num)) (hr.of_le (by norm_num))
    hJ hI hv hmap hp0
  have h3 := BondiConv2.radialThird hf hr hJ hI hv hmap hp0
  rw [h1, h2, h3]
  exact bcl_weighted_algebra hp hV hR hM hw hr2 hr3 hf1 hf2 hf3

end CriticalCollapse.RiEps
