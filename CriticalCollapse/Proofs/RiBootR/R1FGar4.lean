module

public import CriticalCollapse.Proofs.RiBoot.VParam
public import CriticalCollapse.Proofs.RiBoot.SourceProfile

@[expose] public section

namespace CriticalCollapse.RiBootR

open CriticalCollapse.RiBoot GarfExact Set Filter Topology

/-- Graph node R1F-GAR4 (amended):
the n=4, c²=7/8 specialization of the V-form limit is `-12 sqrt 7 * sign c`,
for either sign of c. -/
theorem r1fGar4_four_sign (c K : ℝ) (hc : c^2 = 7/8) (hK : 0 < K) :
    Tendsto (fun V =>
      iteratedDerivWithin 3 (chartG c 4 (-matchingU c K 4 V)) (Iio 0) V)
      (𝓝[<] (0:ℝ)) (𝓝 (-12*Real.sqrt 7 * Real.sign c)) := by
  have h := r1fGar4_vLimit c K (n := 4) (by norm_num) hK
  have hne : c ≠ 0 := by rintro rfl; norm_num at hc
  have hval : -Real.sqrt 2*c*(4:ℝ)*(4-1)*(4-2)*(4-3) = -12*Real.sqrt 7 * Real.sign c := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hcn : c = -Real.sqrt (7/8) := by
        have : Real.sqrt (7/8) = -c := by
          rw [← Real.sqrt_sq (neg_nonneg.2 hn.le), neg_sq, hc]
        linarith
      rw [Real.sign_of_neg hn, hcn]
      have := r1fGar4_negativeFour
      linarith
    · have hcp : c = Real.sqrt (7/8) := by
        rw [← hc, Real.sqrt_sq hp.le]
      rw [Real.sign_of_pos hp, hcp]
      have := r1fGar4_vFour
      linarith
  have h4 : (fun V : ℝ => iteratedDerivWithin 3 (chartG c 4 (-matchingU c K 4 V)) (Iio 0) V
      / |V|^((4:ℝ)-4)) = fun V =>
      iteratedDerivWithin 3 (chartG c 4 (-matchingU c K 4 V)) (Iio 0) V := by
    funext V; simp
  rw [h4, hval] at h
  exact h

/-- Graph node R1F-GAR4 (amended
). Root theorem, for every real c.
(1) On all of D0 (u ≤ v < 0, including Gamma): the fourth-order scalar bounds
    |d_v^4 phi_G| ≤ (15|c|/8)|u|^{-1/2}|v|^{-7/2} and
    |d_u d_v^3 phi_G| ≤ (3|c|/8)|u|^{-3/2}|v|^{-5/2}, and
    |d_v^2 L_G| ≤ 2c²|v|^{-3} with L_G = d_v log Omega_G² (Omega_G² = lapse c,
    so d_v^2 L_G = d_v^3 log lapse), as iterated within-domain derivatives.
(2) Y_G |v|^{7/2} (Y_G = d_v^3 (sqrt r_G d_v phi_G)) has the printed closed form on
    u < v, y = sqrt(v/u), and tends to 15 sqrt 2 c/16 along the matching curve
    C: (u,v) = (-U, -K U^{c²+2}), U -> 0+ (every K > 0).
(3) V-form limit along C (v = -(-V)^{2n}, third V derivative at fixed u, divided by
    |V|^{n-4}): -sqrt 2 c n (n-1)(n-2)(n-3), for every n > 0, K > 0 (C and its
    V-chart are defined only for these).
(4) n = 4, c² = 7/8: the V-form coefficient equals -24 sqrt 2 c = -12 sqrt 7 sgn c
    and the third V derivative tends to -12 sqrt 7 sgn c. -/
theorem r1fGar4 (c : ℝ) :
    (∀ p ∈ D0,
      |partialV D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p| ≤
        (15*|c|/8)*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(7:ℝ)/2) ∧
      |partialU D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p| ≤
        (3*|c|/8)*|p.1|^(-(3:ℝ)/2)*|p.2|^(-(5:ℝ)/2) ∧
      |partialV D0 (partialV D0 (partialV D0 (fun q => Real.log (lapse c q)))) p| ≤
        (2*c^2)*|p.2|^(-3:ℝ)) ∧
    (∀ p ∈ D0, p.1 < p.2 →
      let y := Real.sqrt (p.2/p.1)
      garfY c p*|p.2|^((7:ℝ)/2) =
        -3*Real.sqrt 2*c*(5*y^6-11*y^5-11*y^4+13*y^3+13*y^2-5*y-5)/
          (16*Real.sqrt (1-y)*(1-y)^2*(1+y)^((7:ℝ)/2))) ∧
    (∀ K : ℝ, 0 < K →
      Tendsto (fun U => garfY c (garfMatchingCurve c K U)*
        |(garfMatchingCurve c K U).2|^((7:ℝ)/2))
        (𝓝[>] (0:ℝ)) (𝓝 (15*Real.sqrt 2*c/16))) ∧
    (∀ (n K : ℝ), 0 < n → 0 < K →
      Tendsto (fun V =>
        iteratedDerivWithin 3 (chartG c n (-matchingU c K n V)) (Iio 0) V/|V|^(n-4))
        (𝓝[<] (0:ℝ)) (𝓝 (-Real.sqrt 2*c*n*(n-1)*(n-2)*(n-3)))) ∧
    (c^2 = 7/8 →
      -Real.sqrt 2*c*(4:ℝ)*(4-1)*(4-2)*(4-3) = -12*Real.sqrt 7 * Real.sign c ∧
      ∀ K : ℝ, 0 < K →
        Tendsto (fun V =>
          iteratedDerivWithin 3 (chartG c 4 (-matchingU c K 4 V)) (Iio 0) V)
          (𝓝[<] (0:ℝ)) (𝓝 (-12*Real.sqrt 7 * Real.sign c))) := by
  refine ⟨fun p hp => ?_, fun p hp ht => r1fGar4_ySourceClosed c hp ht,
    fun K hK => r1fGar4_matchingYLimit c K hK,
    fun n K hn hK => r1fGar4_vLimit c K hn hK, fun hc => ⟨?_, fun K hK => r1fGar4_four_sign c K hc hK⟩⟩
  · exact ⟨(r1fGar4_scalarBounds c hp).1, (r1fGar4_scalarBounds c hp).2, r1fGar4_lapse c hp⟩
  · have hne : c ≠ 0 := by rintro rfl; norm_num at hc
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hcn : c = -Real.sqrt (7/8) := by
        have : Real.sqrt (7/8) = -c := by
          rw [← Real.sqrt_sq (neg_nonneg.2 hn.le), neg_sq, hc]
        linarith
      rw [Real.sign_of_neg hn, hcn]
      have := r1fGar4_negativeFour
      linarith
    · have hcp : c = Real.sqrt (7/8) := by
        rw [← hc, Real.sqrt_sq hp.le]
      rw [Real.sign_of_pos hp, hcp]
      have := r1fGar4_vFour
      linarith

end CriticalCollapse.RiBootR
