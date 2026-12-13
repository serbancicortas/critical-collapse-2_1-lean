module

public import CriticalCollapse.Proofs.Rij276.Forcing
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull

/-- Graph node RR-63A-C1, scalar difference equation (RR-63A-CLOSE
L202–206; arXiv v1 L.1188): subtract the actual solution and Garfinkle wave
equations, using derivatives within the same source domain. -/
theorem rr63aC1_differenceWave {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hlt : p.1 < p.2) :
    2*r p*partialU D (partialV D (fun q => φ q-phi c q)) p +
      partialU D r p*partialV D (fun q => φ q-phi c q) p +
      partialV D r p*partialU D (fun q => φ q-phi c q) p = scalarForcing D r c p := by
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have df := hs.2.2.2.2.1.differentiableOn (by norm_num)
  have dg := hG.2.2.2.2.1.differentiableOn (by norm_num)
  have eU := partialU_sub (hs.2.1 p hp) (df p hp) (dg p hp)
  have eV : EqOn (partialV D (fun q => φ q-phi c q))
      (fun q => partialV D φ q-partialV D (phi c) q) D :=
    fun q hq => partialV_sub (hs.2.1 q hq) (df q hq) (dg q hq)
  have eUV : partialU D (partialV D (fun q => φ q-phi c q)) p =
      partialU D (partialV D φ) p-partialU D (partialV D (phi c)) p := by
    rw [partialU_congr eV hp]
    exact partialU_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV hs.2.2.2.2.1 hs.2.1 hp)
      (differentiableWithinAt_partialV hG.2.2.2.2.1 hs.2.1 hp)
  have eGu := Model2.partialU_subset hD0 hs.2.1 hp
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 1 (phi c) D0).differentiableOn (by norm_num) p (hD0 hp))
  have eGv := Model2.partialV_subset hD0 hs.2.1 hp
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 1 (phi c) D0).differentiableOn (by norm_num) p (hD0 hp))
  have eru : partialU D radius p = -(1/2) := by
    simpa [Jet] using partialU_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hs.2.1 p hp)
  have erv : partialV D radius p = 1/2 := by
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hs.2.1 p hp)
  have hw := (hs.2.2.2.2.2.2 p hp).1
  have hg := (hG.2.2.2.2.2.2 p hp).1
  rw [eru,erv] at hg
  have hRG : radius p ≠ 0 := ((garfExact_radius_sign (hD0 hp)).2.1.mpr hlt).ne'
  rw [eUV,eV hp,eU]
  unfold scalarForcing
  rw [← eGu,← eGv]
  field_simp
  linear_combination 2*radius p*hw - 2*r p*hg

end CriticalCollapse.Rij276
