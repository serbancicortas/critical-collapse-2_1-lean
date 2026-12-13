module

public import CriticalCollapse.Proofs.LocexRi184.Comparison
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set

/-- The source Garfinkle triple restricted to the comparison solution domain,
RI-GAPS-A L139–145. The domain inclusion is the source Region I inclusion in D₀;
the landed restriction theorem identifies the frozen within-domain derivatives.
The fields are the frozen Garfinkle functions, without any jet assumptions. -/
noncomputable def garfinkleWithin (C : J0c.RegularCentre) (c : ℝ)
    (hsub : C.D ⊆ garfinkleDomain) : J0c.RegularCentre where
  D := C.D
  a := C.a
  b := C.b
  h := C.h
  Λ := 0
  radius := garfinkleR
  scalar := garfinklePhi c
  lapse := garfinkleOmega2 c
  hab := C.hab
  hb := C.hb
  hh := C.hh
  unique := C.unique
  radiusC2 := ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.1.of_le (by norm_num) |>.mono hsub
  scalarC2 := ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.2.1.mono hsub
  segment := C.segment
  radiusZero := by intro s _; simp [garfinkleR]
  radiusV := by
    intro s hs
    have hp := C.diagonal hs
    rw [Model2.partialV_subset hsub C.unique hp
      (((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))]
    exact ((GarfProv.garfinkleSolves_proof c).2.2 (s,s) (hsub hp) rfl).1
  waveScalar := fun p hp => ((Model2.isDoubleNullSolution_mono
    ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl) hsub C.unique).2.2.2.2.2.2 p hp).1
  waveRadius := fun p hp => ((Model2.isDoubleNullSolution_mono
    ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl) hsub C.unique).2.2.2.2.2.2 p hp).2.1

/-- Graph node RIA-JET (RI-GAPS-A L139–145): the restricted Garfinkle scalar
has exactly the prescribed centre trace on the comparison interval. -/
theorem garfinkleWithin_trace (C : J0c.RegularCentre) (c : ℝ)
    (hsub : C.D ⊆ garfinkleDomain)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c * Real.log (-s)) :
    EqOn C.trace (garfinkleWithin C c hsub).trace (Icc C.a C.b) := by
  intro s hs
  change C.scalar (s,s) = garfinklePhi c (s,s)
  rw [hg s hs]
  exact (((GarfProv.garfinkleSolves_proof c).2.2 (s,s) (hsub (C.diagonal hs)) rfl).2.1).symm

end CriticalCollapse.LocexRi184
