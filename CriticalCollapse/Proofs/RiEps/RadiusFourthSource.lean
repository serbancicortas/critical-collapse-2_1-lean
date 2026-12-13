module

public import CriticalCollapse.Proofs.RiEps.RadiusFourth
public import CriticalCollapse.Proofs.RiEps.RadiusFourthWeights
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §4): the pure-v fourth
radius bound for either actual C3 solution. Ray-v is derived from the
frozen equations, and C3 log lapse follows from positive C3 squared lapse.
The numerical log-lapse bounds must be supplied in their corrected form,
including the epsilon A3 cap; no clean-lapse analogue is assumed. -/
theorem radiusFourthV_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) {B U V : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hr : 0 ≤ r p) (hrU : r p ≤ U) (hp1 : |partialV D r p| ≤ 1)
    (hr2 : |partialV D (partialV D r) p| ≤ B/V)
    (hr3 : |partialV D (partialV D (partialV D r)) p| ≤ B/V^2)
    (ha : |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)))
    (hav : |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V)
    (havv : |partialV D (partialV D (partialV D phi)) p| ≤
      B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2)
    (hlv : |partialV D (fun q => Real.log (O q)) p| ≤ B/V)
    (hlvv : |partialV D (partialV D (fun q => Real.log (O q))) p| ≤ B/V^2)
    (hlvvv : |partialV D (partialV D (partialV D (fun q => Real.log (O q)))) p| ≤ B/V^3) :
    |partialV D (partialV D (partialV D (partialV D r))) p| ≤ (B+11*B^2+B^3)/V^3 := by
  have hr4 : ContDiffOn ℝ 4 r D := hs.2.2.2.1
  have hr2c : ContDiffOn ℝ 2 r D := hr4.of_le (by norm_num)
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (O q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have heq : EqOn (partialV D (partialV D r))
      (fun q => partialV D r q*partialV D (fun x => Real.log (O x)) q-
        r q*(partialV D phi q)^2) D := by
    intro q hq
    have hh := (BPIds2.gt04_constraints_of_ray hs.2.1 hr2c
      (hs.2.2.1.of_le (by norm_num)) hq (hs.2.2.2.2.2.1 q hq)
      (hs.2.2.2.2.2.2 q hq).2.2.2.1 (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
    dsimp only [GT03.constraintV] at hh
    linarith only [hh]
  rw [radiusFourthV_of_ray hs.2.1 hr4 hs.2.2.2.2.1 hlog heq hp]
  exact radiusFourthV_algebra hB hU hV hVU (by positivity)
    (halfPowerScale_sq hU hV) hr hrU hp1 hr2 hr3 ha hav havv hlv hlvv hlvvv

end CriticalCollapse.RiEps
