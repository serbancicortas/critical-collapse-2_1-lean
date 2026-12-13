module

public import CriticalCollapse.Proofs.LocexRi184.Jets

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set

/-- The source centre problem of RI-GAPS-A L82–88, obtained from the frozen
classical solution carrier on a closed centre interval and its outward tube.
Only the radius gauge r=0 and partialV r=1/2 is required; the lapse-derivative
conclusions of RIA-JET are not assumed through the stronger centre-data predicate. -/
def centreOfSolution {D : Set (ℝ × ℝ)} {Q r φ : ℝ × ℝ → ℝ} {Λ a b h : ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Q r φ)
    (hab : a < b) (hb : b < 0) (hh : 0 < h)
    (hsegment : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D)
    (hzero : ∀ s ∈ Icc a b, r (s,s) = 0)
    (hrV : ∀ s ∈ Icc a b, partialV D r (s,s) = 1/2) : J0c.RegularCentre where
  D := D
  a := a
  b := b
  h := h
  Λ := Λ
  radius := r
  scalar := φ
  lapse := Q
  hab := hab
  hb := hb
  hh := hh
  unique := hsol.2.1
  radiusC2 := hsol.2.2.2.1.of_le (by norm_num)
  scalarC2 := hsol.2.2.2.2.1
  segment := hsegment
  radiusZero := hzero
  radiusV := hrV
  waveScalar := fun p hp => (hsol.2.2.2.2.2.2 p hp).1
  waveRadius := fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1

end CriticalCollapse.LocexRi184
