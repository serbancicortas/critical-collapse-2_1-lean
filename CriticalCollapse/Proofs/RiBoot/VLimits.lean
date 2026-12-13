module

public import CriticalCollapse.Proofs.RiBoot.VCalculus
public import CriticalCollapse.Proofs.RiBoot.VProfiles

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact GarfEight Set Filter Topology

/-- Graph node R1F-GAR4: the positive square
root of |v| is exactly |V|^n for the real-power coordinate change. -/
theorem r1fGar4_chartRoot (n u : ℝ) {V : ℝ} (hV : V < 0) :
    b (u,chartV n V) = (-V)^n := by
  have hT : 0 < -V := neg_pos.2 hV
  have h2n : (-V)^(2*n) = ((-V)^n)^2 := by
    convert Real.rpow_mul_natCast hT.le n 2 using 1
    congr 1
    ring
  simp only [b,chartV,neg_neg,h2n,Real.sqrt_sq (Real.rpow_nonneg hT.le n)]

/-- Graph node R1F-GAR4: every coordinate
power occurring in the four-term chain rule is a rational expression in |V| and b. -/
theorem r1fGar4_chartPower (n u : ℝ) {V : ℝ} (hV : V < 0) (j : ℕ) :
    (-V)^(2*n-(j:ℝ)) = (b (u,chartV n V))^2/(-V)^j := by
  have hT : 0 < -V := neg_pos.2 hV
  rw [Real.rpow_sub_natCast hT.ne',r1fGar4_chartRoot n u hV]
  congr 1
  convert Real.rpow_mul_natCast hT.le n 2 using 1
  congr 1
  ring

/-- Graph node R1F-GAR4: exact
normalized expression for the actual third V derivative. -/
theorem r1fGar4_vClosed (c u : ℝ) {n V : ℝ} (hn : 0 < n)
    (hV : V ∈ chartInterior n u) :
    iteratedDerivWithin 3 (chartG c n u) (Iio 0) V/|V|^(n-4) =
      vProfile c n (b (u,chartV n V)/a (u,chartV n V)) := by
  have hp : (u,chartV n V) ∈ D0 :=
    ⟨hV.2.le,neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.2 hV.1) _)⟩
  let p := (u,chartV n V)
  let B := b p
  let T := -V
  have hT : 0 < T := neg_pos.2 hV.1
  have hB : 0 < B := (garfExact_roots hp).2.1
  have hp1 := r1fGar4_chartPower n u hV.1 1
  have hp2 := r1fGar4_chartPower n u hV.1 2
  have hp3 := r1fGar4_chartPower n u hV.1 3
  have hp4 := r1fGar4_chartPower n u hV.1 4
  norm_num only [Nat.cast_ofNat,Nat.cast_one,pow_one] at hp1 hp2 hp3 hp4
  have hscale : |V|^(n-4) = B/T^4 := by
    rw [abs_of_neg hV.1]
    change T^(n-4) = B/T^4
    have hh := Real.rpow_sub_natCast hT.ne' n 4
    norm_num only [Nat.cast_ofNat] at hh
    have hbpow : T^n = B := (r1fGar4_chartRoot n u hV.1).symm
    rw [hh,hbpow]
  have hd1 : chartJacobian n V = 2*n*B^2/T := by
    dsimp only [chartJacobian]
    rw [hp1]
    ring
  have hd2 : chartD2 n V = -2*n*(2*n-1)*B^2/T^2 := by
    dsimp only [chartD2]
    rw [hp2]
    ring
  have hd3 : chartD3 n V = 2*n*(2*n-1)*(2*n-2)*B^2/T^3 := by
    dsimp only [chartD3]
    rw [hp3]
    ring
  have hd4 : chartD4 n V = -2*n*(2*n-1)*(2*n-2)*(2*n-3)*B^2/T^4 := by
    dsimp only [chartD4]
    rw [hp4]
    ring
  obtain ⟨h0,h1,h2⟩ := r1fGar4_lowerProfiles c hp hV.2
  have h3 := r1fGar4_yClosed c hp hV.2
  have hw : |p.2|^((7:ℝ)/2) = B^7 := by
    rw [abs_of_neg hp.2,Real.rpow_div_two_eq_sqrt _ (neg_nonneg.2 hp.2.le)]
    exact Real.rpow_natCast _ 7
  rw [r1fGar4_yProduct c hp hV.2] at h3
  change garfG3 c p*|p.2|^((7:ℝ)/2) = _ at h3
  rw [hw] at h3
  rw [r1fGar4_chartThird c u hn hV]
  have he : chartG3 c n u V/|V|^(n-4) =
      -(2*n)*(2*n-1)*(2*n-2)*(2*n-3)*((sqrtRadius p*phiV c p)*B)+
      (4*(2*n)^2*(2*n-1)*(2*n-2)+3*(2*n)^2*(2*n-1)^2)*(garfG1 c p*B^3)-
      6*(2*n)^3*(2*n-1)*(garfG2 c p*B^5)+(2*n)^4*(garfG3 c p*B^7) := by
    dsimp only [chartG3]
    rw [hd1,hd2,hd3,hd4,hscale]
    field_simp [hT.ne',hB.ne']
    ring
  rw [he]
  change _ = vProfile c n (b p/a p)
  change (sqrtRadius p*phiV c p)*B = _ at h0
  change garfG1 c p*B^3 = _ at h1
  change garfG2 c p*B^5 = _ at h2
  rw [h0,h1,h2,h3]
  rfl

/--: the V coordinate of a point of C,
parametrized by U=|u| as in the original matching curve. -/
noncomputable def matchingV (c K n U : ℝ) : ℝ :=
  -(K*U^(c^2+2))^(1/(2*n))

/-- Graph node R1F-GAR4: the inverse
V-coordinate gives exactly the same source matching-curve point. -/
theorem r1fGar4_matchingV (c K : ℝ) {n U : ℝ} (hn : 0 < n) (hK : 0 < K) (hU : 0 < U) :
    matchingV c K n U < 0 ∧
    chartV n (matchingV c K n U) = (garfMatchingCurve c K U).2 := by
  have hbase : 0 < K*U^(c^2+2) := mul_pos hK (Real.rpow_pos_of_pos hU _)
  constructor
  · exact neg_neg_of_pos (Real.rpow_pos_of_pos hbase _)
  · dsimp only [matchingV,chartV,garfMatchingCurve]
    rw [neg_neg,← Real.rpow_mul hbase.le]
    rw [show (1/(2*n))*(2*n) = 1 by field_simp]
    simp only [Real.rpow_one]
    ring

/-- Graph node R1F-GAR4: the requested
V-form limit along C, with derivatives taken first at fixed u. -/
theorem r1fGar4_matchingVLimit (c K : ℝ) {n : ℝ} (hn : 0 < n) (hK : 0 < K) :
    Tendsto (fun U =>
      iteratedDerivWithin 3 (chartG c n (garfMatchingCurve c K U).1) (Iio 0)
        (matchingV c K n U)/|matchingV c K n U|^(n-4))
      (𝓝[>] (0:ℝ)) (𝓝 (-Real.sqrt 2*c*n*(n-1)*(n-2)*(n-3))) := by
  have he : (fun U => iteratedDerivWithin 3
      (chartG c n (garfMatchingCurve c K U).1) (Iio 0) (matchingV c K n U)/
        |matchingV c K n U|^(n-4)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun U => vProfile c n (b (garfMatchingCurve c K U)/a (garfMatchingCurve c K U))) := by
    filter_upwards [self_mem_nhdsWithin,r1fGar4_matchingDomain c K hK] with U hU hdom
    obtain ⟨hV,hchart⟩ := r1fGar4_matchingV c K hn hK hU
    have hint : matchingV c K n U ∈ chartInterior n (garfMatchingCurve c K U).1 := by
      exact ⟨hV,hchart ▸ hdom.2⟩
    rw [r1fGar4_vClosed c _ hn hint,hchart]
  have h := (r1fGar4_vProfileContinuous c n).tendsto.comp (r1fGar4_matchingRatio c K hK)
  rw [r1fGar4_vProfileZero] at h
  exact h.congr' he.symm

/-- Graph node R1F-GAR4: at n=4 the actual
V-form limit on the paper curve is -12 sqrt(7). -/
theorem r1fGar4_matchingVLimit_four (K : ℝ) (hK : 0 < K) :
    Tendsto (fun U => iteratedDerivWithin 3
      (chartG (Real.sqrt (7/8)) 4 (garfMatchingCurve (Real.sqrt (7/8)) K U).1) (Iio 0)
        (matchingV (Real.sqrt (7/8)) K 4 U)/|matchingV (Real.sqrt (7/8)) K 4 U|^(4-4:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (-12*Real.sqrt 7)) := by
  have h := r1fGar4_matchingVLimit (Real.sqrt (7/8)) K (n := 4) (by norm_num) hK
  rwa [r1fGar4_vFour] at h

end CriticalCollapse.RiBoot
