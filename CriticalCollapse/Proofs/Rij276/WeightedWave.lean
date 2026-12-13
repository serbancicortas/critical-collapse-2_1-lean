module

public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import CriticalCollapse.Proofs.Rij276.WaveDifference

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull

/-- Paper L1133 (RR-63A-CLOSE L206): w is the source weighted scalar
error sqrt(r) times the difference from the Garfinkle scalar. -/
noncomputable def weightedScalar (r φ : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (r p)*(φ p-phi c p)

/-- Graph node RR-63A-C1, clause 6.3 (RR-63A-CLOSE L206–207;
arXiv v1 L.1192): the exact weighted scalar wave equation, with all partials
within the solution domain. The last denominator 4 r sqrt(r) is exactly
4 r^(3/2) on the positive-radius domain of this equation. -/
theorem rr63aC1_weightedWave {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D)
    (hlt : p.1 < p.2) (hrp : 0 < r p) :
    partialU D (partialV D (weightedScalar r φ c)) p =
      scalarForcing D r c p/(2*Real.sqrt (r p)) +
      (Λ/4)*(φ p-phi c p)*Real.sqrt (r p)*Ω p -
      (φ p-phi c p)*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) := by
  have hφG : ContDiffOn ℝ 2 (phi c) D :=
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hm := sqrtProduct_mixed hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (hs.2.2.2.2.1.sub hφG) hp hrp
  have hw := rr63aC1_differenceWave (c := c) hs hD0 hp hlt
  have hrw := (hs.2.2.2.2.2.2 p hp).2.1
  have hS : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hSq := Real.sq_sqrt hrp.le
  have hsolve : partialU D (partialV D (fun q => φ q-phi c q)) p =
      (scalarForcing D r c p - partialU D r p*partialV D (fun q => φ q-phi c q) p -
        partialV D r p*partialU D (fun q => φ q-phi c q) p)/(2*r p) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hrp.ne')).2
    linarith only [hw]
  have hsolveR : partialU D (partialV D r) p = Λ*Ω p*r p/2 := by linarith only [hrw]
  change partialU D (partialV D (fun q => Real.sqrt (r q)*(φ q-phi c q))) p = _
  rw [hm,hsolve,hsolveR]
  generalize hroot : Real.sqrt (r p) = S at *
  rw [← hSq]
  field_simp
  ring

end CriticalCollapse.Rij276
