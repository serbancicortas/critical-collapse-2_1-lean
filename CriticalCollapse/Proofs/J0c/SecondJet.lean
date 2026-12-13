module

public import CriticalCollapse.Proofs.J0c.Calculus
public import CriticalCollapse.Proofs.J0c.Carrier

@[expose] public section

namespace CriticalCollapse.J0c

open Set

/-- Graph node RR-63-DC2-J0: the centre radius
u derivative follows by differentiating its zero trace on the closed centre interval. -/
theorem rr63Dc2J0_radiusU (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialU C.D C.radius (s, s) = -1 / 2 := by
  have hd := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_of_contDiffOn C.radiusC2 (by norm_num) (C.diagonal hs))
    (fun t ht => C.diagonal ht)
  have hz : HasDerivWithinAt (fun t => C.radius (t, t)) 0 (Icc C.a C.b) s :=
    (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr C.radiusZero (C.radiusZero s hs)
  have he := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hd hz
  rw [C.radiusV s hs] at he
  linarith

/-- Graph node RR-63-DC2-J0: all three second radius
jets vanish, for arbitrary real Λ and at both closed-interval endpoints. -/
theorem rr63Dc2J0_radiusSecond (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialU C.D (partialV C.D C.radius) (s, s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s, s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s, s) = 0 := by
  have hp := C.diagonal hs
  have hcomm := DoubleNull.partialU_partialV_comm C.radiusC2 C.unique hp (C.closureInterior hs)
  have huv : partialU C.D (partialV C.D C.radius) (s, s) = 0 := by
    have he := C.waveRadius (s, s) hp
    rw [C.radiusZero s hs] at he
    linarith
  have hdv := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialV C.radiusC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hzv : HasDerivWithinAt (fun t => partialV C.D C.radius (t, t)) 0 (Icc C.a C.b) s :=
    (hasDerivWithinAt_const s (Icc C.a C.b) (1 / 2)).congr C.radiusV (C.radiusV s hs)
  have hev := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hdv hzv
  have hdu := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialU C.radiusC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hzu : HasDerivWithinAt (fun t => partialU C.D C.radius (t, t)) 0 (Icc C.a C.b) s :=
    (hasDerivWithinAt_const s (Icc C.a C.b) (-1 / 2)).congr
      (fun t ht => rr63Dc2J0_radiusU C ht) (rr63Dc2J0_radiusU C hs)
  have heu := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hdu hzu
  rw [← hcomm] at heu
  exact ⟨huv, by linarith, by linarith⟩

/-- Graph node RR-63-DC2-J0: the first scalar jets
agree on the entire centre interval. -/
theorem rr63Dc2J0_scalarFirst (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialU C.D C.scalar (s, s) = partialV C.D C.scalar (s, s) :=
  Alg30.rr63Dc2J0_scalarFirstJet (C.radiusZero s hs) (rr63Dc2J0_radiusU C hs)
    (C.radiusV s hs) (C.waveScalar (s, s) (C.diagonal hs))

/-- Graph node RR-63-DC2-J0: tangential
and transverse differentiation determine the two pure scalar jets as three mixed jets. -/
theorem rr63Dc2J0_scalarRatios (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialV C.D (partialV C.D C.scalar) (s, s) =
      3 * partialU C.D (partialV C.D C.scalar) (s, s) ∧
    partialU C.D (partialU C.D C.scalar) (s, s) =
      3 * partialU C.D (partialV C.D C.scalar) (s, s) := by
  have hp := C.diagonal hs
  have hc := DoubleNull.partialU_partialV_comm C.scalarC2 C.unique hp (C.closureInterior hs)
  have hrc := DoubleNull.partialU_partialV_comm C.radiusC2 C.unique hp (C.closureInterior hs)
  obtain ⟨hrm, hrv, _⟩ := rr63Dc2J0_radiusSecond C hs
  have ht := rr63Dc2J0_transverse C.unique C.radiusC2 C.scalarC2 hp C.hh
    (C.segment s hs) (C.radiusZero s hs) (rr63Dc2J0_radiusU C hs) (C.radiusV s hs)
    (by rw [← hrc]; exact hrm) hrv
    (fun t ht => C.waveScalar (s, s + t) (C.segment s hs t ht))
  have hdu := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialU C.scalarC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hdv := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialV C.scalarC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hz : HasDerivWithinAt
      (fun t => partialV C.D C.scalar (t, t) - partialU C.D C.scalar (t, t))
      0 (Icc C.a C.b) s := by
    apply (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr
    · intro t ht
      exact sub_eq_zero.mpr (rr63Dc2J0_scalarFirst C ht).symm
    · exact sub_eq_zero.mpr (rr63Dc2J0_scalarFirst C hs).symm
  have he := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ (hdv.sub hdu) hz
  rw [← hc] at ht he
  constructor <;> linarith

/-- Graph node RR-63-DC2-J0: differentiation of g,
the scalar centre datum, uses the sum of the within-domain null partials. -/
theorem rr63Dc2J0_traceFirst (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    derivWithin C.trace (Icc C.a C.b) s =
      partialU C.D C.scalar (s, s) + partialV C.D C.scalar (s, s) := by
  exact (hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_of_contDiffOn C.scalarC2 (by norm_num) (C.diagonal hs))
    (fun t ht => C.diagonal ht)).derivWithin (uniqueDiffOn_Icc C.hab s hs)

/-- Graph node RR-63-DC2-J0: the second centre derivative
is the sum of the four within-domain null second derivatives, including at the endpoints. -/
theorem rr63Dc2J0_traceSecond (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s =
      (partialU C.D (partialU C.D C.scalar) (s, s) +
        partialV C.D (partialU C.D C.scalar) (s, s)) +
      (partialU C.D (partialV C.D C.scalar) (s, s) +
        partialV C.D (partialV C.D C.scalar) (s, s)) := by
  have hp := C.diagonal hs
  have hdu := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialU C.scalarC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hdv := hasDerivWithinAt_diagonal
    (DoubleNull.differentiableWithinAt_partialV C.scalarC2 C.unique hp)
    (fun t ht => C.diagonal ht)
  have hg : HasDerivWithinAt (derivWithin C.trace (Icc C.a C.b))
      ((partialU C.D (partialU C.D C.scalar) (s, s) +
        partialV C.D (partialU C.D C.scalar) (s, s)) +
       (partialU C.D (partialV C.D C.scalar) (s, s) +
        partialV C.D (partialV C.D C.scalar) (s, s))) (Icc C.a C.b) s :=
    (hdu.add hdv).congr (fun t ht => rr63Dc2J0_traceFirst C ht) (rr63Dc2J0_traceFirst C hs)
  exact hg.derivWithin (uniqueDiffOn_Icc C.hab s hs)

/-- Graph node RR-63-DC2-J0: the universal scalar
2-jet is (g''/8, 3g''/8, 3g''/8), including at the endpoints. Only the source's C²
regularity, wave equations and centre gauge are assumed; Λ is any real number. -/
theorem rr63Dc2J0_scalarSecondJet (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₂ := derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s
    partialU C.D (partialV C.D C.scalar) (s, s) = g₂ / 8 ∧
    partialV C.D (partialV C.D C.scalar) (s, s) = 3 * g₂ / 8 ∧
    partialU C.D (partialU C.D C.scalar) (s, s) = 3 * g₂ / 8 := by
  dsimp only
  have hc := DoubleNull.partialU_partialV_comm C.scalarC2 C.unique
    (C.diagonal hs) (C.closureInterior hs)
  have hg₂ := rr63Dc2J0_traceSecond C hs
  obtain ⟨hvv, huu⟩ := rr63Dc2J0_scalarRatios C hs
  rw [← hc] at hg₂
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Graph node RR-63-DC2-J0 ( C-2):
Lemma J in full, with the first scalar jets g'/2 and the universal second jets, for every
real Λ (including zero) and every point of the closed centre interval. -/
theorem rr63Dc2J0 (C : RegularCentre) {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₁ := derivWithin C.trace (Icc C.a C.b) s
    let g₂ := derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s
    partialU C.D C.radius (s, s) = -1 / 2 ∧
    partialU C.D (partialV C.D C.radius) (s, s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s, s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s, s) = 0 ∧
    partialU C.D C.scalar (s, s) = g₁ / 2 ∧
    partialV C.D C.scalar (s, s) = g₁ / 2 ∧
    partialU C.D (partialV C.D C.scalar) (s, s) = g₂ / 8 ∧
    partialV C.D (partialV C.D C.scalar) (s, s) = 3 * g₂ / 8 ∧
    partialU C.D (partialU C.D C.scalar) (s, s) = 3 * g₂ / 8 := by
  obtain ⟨hrm, hrv, hru⟩ := rr63Dc2J0_radiusSecond C hs
  have hf := rr63Dc2J0_scalarFirst C hs
  have hg := rr63Dc2J0_traceFirst C hs
  exact ⟨rr63Dc2J0_radiusU C hs, hrm, hrv, hru,
    by linarith, by linarith, rr63Dc2J0_scalarSecondJet C hs⟩

end CriticalCollapse.J0c
