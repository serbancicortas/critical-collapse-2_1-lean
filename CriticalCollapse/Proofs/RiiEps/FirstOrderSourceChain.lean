module

public import CriticalCollapse.Proofs.RiiEps.FirstScalarSolution
public import CriticalCollapse.Proofs.RiiEps.FirstLapseStep
public import CriticalCollapse.Proofs.RiiEps.FirstRadiusSecondStep

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, G1/S1, L.2701 and G2
(STRIP2-CLOSE sections 4.2--4.3): the complete first-order analytic
chain on actual frozen solution fields. One threshold and one common
coefficient precede every endpoint and solution. Only primitive geometry,
zeroth lapse and the three actual edge data rows are inputs; the two
scalar estimates, first lapse estimate and second radius estimate are
proved in dependency order. A,B,K are standing universal parameters.
This is not the full G0--G4/REG export or its missing source adapters. -/
theorem first_order_source_chain (a n A B K L : ℝ)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        |p.1|/4 ≤ r p ∧ |r p| ≤ B*|p.1| ∧
        |partialV (strip (-Umax) (-T) (-W)) r p| ≤
          B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B ∧
        Omega2 p ≤ B*|p.1|^a) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^(n-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^(n-1-n/(a+2)))) →
      ∀ p ∈ strip (-Umax) (-T) (-W),
        |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q)) p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r) p| ≤
          C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)) := by
  obtain ⟨U0,hU0,hU01,S,hS,hscalar⟩ :=
    first_scalar_uniform_solution_bounds a n A B K ha (by linarith) hA hB hK
  let E := 1+A+B+S
  let F := E+(E^2+|L| * E/2)*(1+2*K)
  let J := 1+E+F
  let C := J+5*J^3
  have hE1 : 1 ≤ E := by dsimp [E]; linarith
  have hE : 0 ≤ E := by linarith
  have hAE : A ≤ E := by dsimp [E]; linarith
  have hBE : B ≤ E := by dsimp [E]; linarith
  have hSE : S ≤ E := by dsimp [E]; linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hJ1 : 1 ≤ J := by dsimp [J]; linarith
  have hJ : 0 ≤ J := by linarith
  have hEJ : E ≤ J := by dsimp [J]; linarith
  have hFJ : F ≤ J := by dsimp [J]; linarith
  have hJC : J ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hRC : 5*J^3 ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U0,hU0,hU01,C,hC,?_⟩
  intro T Umax W hT hTU hUU hW hW1 hwidth Omega2 r phi hsol hgeom hDT hN hDTL
  let D := strip (-Umax) (-T) (-W)
  have hG (p : ℝ × ℝ) (hp : p ∈ D) := hgeom p hp
  have hscalar' := hscalar T Umax W L hT hTU hUU hW hW1 hwidth Omega2 r phi hsol
    (fun p hp => ⟨(hG p hp).1,(hG p hp).2.2.1,(hG p hp).2.2.2.1⟩) hDT hN
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| :=
    abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  have hpointW (p : ℝ × ℝ) (hp : p ∈ D) : |p.2| ≤ 1 := by
    have hw : |p.2| ≤ W := by
      rw [abs_of_nonpos hp.2.2]; linarith [hp.2.1]
    exact hw.trans hW1
  have scale {x z c d : ℝ} (hx : |x| ≤ c*z) (hz : 0 ≤ z) (hcd : c ≤ d) : |x| ≤ d*z :=
    hx.trans (mul_le_mul_of_nonneg_right hcd hz)
  have hpu (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D phi p| ≤ E*|p.1|^(-(1 : ℝ)) :=
    scale (hscalar' p hp).2 (Real.rpow_nonneg (hU p hp).le _) hSE
  have hpv (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialV D phi p| ≤ E*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) :=
    scale (hscalar' p hp).1
      (add_nonneg (Real.rpow_nonneg (hU p hp).le _)
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hU p hp).le _))) hSE
  have hlapse : ∀ p ∈ D,
      |partialV D (fun q => Real.log (Omega2 q)) p| ≤
        F*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) := by
    apply first_lapse_from_solution hT ha hn hK hE hwidth hsol
    · intro p hp
      refine ⟨hpu p hp,hpv p hp,?_⟩
      exact (hG p hp).2.2.2.2.trans
        (mul_le_mul_of_nonneg_right hBE (Real.rpow_nonneg (hU p hp).le _))
    · intro t ht
      exact scale (hDTL t ht)
        (add_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg ht.1 _)) hAE
  intro p hp
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hT))]
    linarith [hp.1.1,hUU,hU01]
  have hscalarJ := scale (hpv p hp)
    (add_nonneg (Real.rpow_nonneg (hU p hp).le _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hU p hp).le _))) hEJ
  have hlapseJ := scale (hlapse p hp)
    (add_nonneg (Real.rpow_nonneg (hU p hp).le _) (Real.rpow_nonneg (abs_nonneg _) _)) hFJ
  have hr2 := first_radius_second_from_solution hsol hp (hU p hp) hU1
    (abs_nonneg p.2) (hpointW p hp) ha hn hJ1
    (scale (hG p hp).2.1 (hU p hp).le (hBE.trans hEJ))
    (scale (hG p hp).2.2.1
      (add_nonneg (Real.rpow_nonneg (hU p hp).le _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hBE.trans hEJ)) hlapseJ hscalarJ
  refine ⟨scale hscalarJ
    (add_nonneg (Real.rpow_nonneg (hU p hp).le _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hU p hp).le _))) hJC,
    scale (hpu p hp) (Real.rpow_nonneg (hU p hp).le _) (hEJ.trans hJC),
    scale hlapseJ
      (add_nonneg (Real.rpow_nonneg (hU p hp).le _) (Real.rpow_nonneg (abs_nonneg _) _)) hJC,
    scale hr2 ?_ hRC⟩
  exact add_nonneg
    (add_nonneg (Real.rpow_nonneg (hU p hp).le _)
      (mul_nonneg (Real.rpow_nonneg (hU p hp).le _) (Real.rpow_nonneg (abs_nonneg _) _)))
    (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.RiiEps
