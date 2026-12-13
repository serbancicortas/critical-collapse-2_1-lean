module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitQuotient
public import CriticalCollapse.Proofs.Riasm275.MetricDerivativeJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): a cubic source remainder with zero third jet lifts after
division by rho to a remainder with zero actual Cartesian second partial.
All source jets and mean-value estimates are within the specified domain. -/
theorem orbitQuotient_second_of_source {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hhalf : ∀ q ∈ D, q.1 ≤ q.2)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hzero : ∀ s, (s,s) ∈ D → f (s,s) = 0)
    (hfirst : ∀ s, (s,s) ∈ D → fderivWithin ℝ f D (s,s) = 0)
    (hsecond : ∀ s, (s,s) ∈ D → fderivWithin ℝ (fderivWithin ℝ f D) D (s,s) = 0)
    (hp : (t,t) ∈ D)
    (hthird : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D (t,t) = 0)
    (l : Fin 3) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => radialQuotient f (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) 0 (cartesianDomain D) ![t,0,0] := by
  have hz : ∀ q ∈ D, f (centreProjection q) = 0 :=
    fun q hq => hzero ((q.1+q.2)/2) (hproj q hq)
  have hdfz : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0 :=
    fun q hq => hfirst ((q.1+q.2)/2) (hproj q hq)
  have ha (s : ℝ) (hs : (s,s) ∈ D) :
      HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient f) 0 D (s,s) :=
    radialQuotient_hasFDeriv_zero hD hconv (hf.of_le (by norm_num)) hhalf hproj hz hs
      (hfirst s hs) (hsecond s hs)
  have hg (v : ℝ × ℝ) : ContDiffOn ℝ 2 (fun q => fderivWithin ℝ f D q v) D :=
    (hf.fderivWithin hD (m := 2) (by norm_num)).clm_apply contDiffOn_const
  have hgfirst (v : ℝ × ℝ) :
      fderivWithin ℝ (fun q => fderivWithin ℝ f D q v) D (t,t) = 0 := by
    rw [fderivWithin_clm_apply (hD _ hp)
      ((hf.fderivWithin hD (m := 2) (by norm_num)).differentiableOn (by norm_num) _ hp)
      (differentiableWithinAt_const (c := v)),hsecond t hp]
    simp
  have hgdiv (v : ℝ × ℝ) :
      HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient (fun q => fderivWithin ℝ f D q v)) 0 D (t,t) := by
    apply radialQuotient_hasFDeriv_zero hD hconv (hg v) hhalf hproj
      (fun q hq => ?_) hp (hgfirst v) (sourcePartial_second_zero hD hf hp hthird v)
    rw [hdfz q hq]
    simp
  have hU : HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient (partialU D f)) 0 D (t,t) := by
    convert hgdiv (1,0) using 1
    rfl
  have hV : HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient (partialV D f)) 0 D (t,t) := by
    convert hgdiv (0,1) using 1
    rfl
  exact orbitQuotient_second_zero hD hE (hf.differentiableOn (by norm_num)) hp ha hU hV
    (radialSquareQuotient_hasFDeriv_zero hD hconv hf hhalf hproj hz hdfz hp (hsecond t hp) hthird) l

end CriticalCollapse.Riasm275.MetricBridge
