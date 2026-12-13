module

public import CriticalCollapse.Proofs.RrChainC.DTBackgroundTrace
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.RrChainD.GOverlapLapseAlgebra
public import CriticalCollapse.Proofs.Ria279.LapseRadius
public import CriticalCollapse.Proofs.Ria279.LapseParentFive
public import CriticalCollapse.Proofs.Ria279.C3LapseParentFive
public import CriticalCollapse.Proofs.RrChainB.JetLinearity
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainC Ria279 GarfExact Ri211 Riabc272 Rij276

/-- STRIP2-CLOSE §3.1, repair of the negative Region I portion of the
outgoing cone. The difference between the actual and Garfinkle log
lapses obeys the three outgoing bounds after the source power change
of coordinates, including the endpoints of each closed subinterval. -/
theorem strip2G_regionILapseError_fixedSign (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ), left < right → right < 0 →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      ∀ V ∈ Icc left right,
      let F := fun x => Real.log (Ω (u,inverseOutgoingChart n x)) -
        Real.log (garfinkleOmega2 c (u,inverseOutgoingChart n x))
      |iteratedDerivWithin 1 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 2 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 3 F (Icc left right) V| ≤ C*(|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2)) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C1,hC1,U1,hU1,H1⟩ := mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨C2,hC2,U2,hU2,H2⟩ := mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨C3,hC3,U3,hU3,H3⟩ := mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨US,hUS,HS⟩ := regionI_higherSmoothness5 c Λ hΛ hcB.1 hcB.2.1
  let U := min 1 (min U1 (min U2 (min U3 US)))
  let K := (4 : ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  let Q := C1+C2+C3
  let L := |Λ|/2
  let B := (1+2*(n : ℝ))^3*(Q+L+Q*K^(-(1 : ℝ)/2))
  have hB : 0 < B := by dsimp [B,Q,L]; positivity
  have hU : 0 < U := lt_min one_pos (lt_min hU1 (lt_min hU2 (lt_min hU3 hUS)))
  refine ⟨U,hU,5*B,by positivity,?_⟩
  intro uIn huIn Ω r φ hs hd u left right hlr hr0 hmap V hV e
  let S := regionI c Λ uIn
  let I := Icc left right
  let E := fun p => Real.log (Ω p)-Real.log (garfinkleOmega2 c p)
  let q := (u,inverseOutgoingChart n V)
  let T := |u|
  let W := |V|
  have hq : q ∈ S := hmap V hV
  have hu0 : u < 0 := hq.2.1
  have hV0 : V < 0 := hV.2.trans_lt hr0
  have hT : 0 < T := abs_pos.mpr hu0.ne
  have hW : 0 < W := abs_pos.mpr hV0.ne
  have hT1 : T ≤ 1 := by
    dsimp [T]
    rw [abs_of_neg hu0]
    linarith only [hq.1,huIn.1,min_le_left (1 : ℝ) (min U1 (min U2 (min U3 US)))]
  have hregion : S = regionK (c^2) K uIn := regionI_eq_regionK (by linarith [hcB.1])
  have hD : S ⊆ D0 := by rw [hregion]; exact regionK_subset_D0 hK
  have hY : |q.2| = W^(2*(n : ℝ)) := by
    dsimp [q,W]
    rw [inverseOutgoingChart,abs_neg,abs_of_pos (pow_pos (neg_pos.mpr hV0) _),abs_of_neg hV0,
      show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,Real.rpow_natCast]
  have hW1 : W ≤ 1 := by
    have hy : |q.2| ≤ T := abs_le_abs_of_nonpos (hD hq).2.le hq.2.2.1
    rw [hY] at hy
    by_contra! h
    exact (Real.one_lt_rpow h (by positivity : 0 < 2*(n : ℝ))).not_ge (hy.trans hT1)
  have hcurve : K*T^(c^2+2) ≤ W^(2*(n : ℝ)) := by
    rw [← hY,abs_of_neg (hD hq).2]
    rw [hregion] at hq
    linarith only [hq.2.2.2]
  have hUI1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUI2 : U ≤ U2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUI3 : U ≤ U3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUIS : U ≤ US := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have cut {A : ℝ} (hA : U ≤ A) : uIn ∈ Ico (-A) 0 :=
    ⟨by linarith only [huIn.1,hA],huIn.2⟩
  have hΩ : ContDiffOn ℝ 3 Ω S := (HS uIn (cut hUIS) Ω r φ hs hd).1.of_le (by simp)
  have hpos : ∀ p ∈ S, 0 < Ω p := hs.2.2.2.2.2.1
  have hLog := hΩ.log (fun p hp => (hpos p hp).ne')
  have hGLog : ContDiffOn ℝ 3 (fun p => Real.log (garfinkleOmega2 c p)) S :=
    (((garfExact_lapse_smooth c).1.of_le (by simp) : ContDiffOn ℝ 3 (logLapse c) D0).mono
      hD).congr (fun p hp => by rw [GarfProv.lapse_eq c (hD hp),lapse,Real.log_exp])
  have hE : ContDiffOn ℝ 3 E S := hLog.sub hGLog
  have hlinear (j : ℕ) (hj : j ≤ 3) :=
    RrChainB.mixedJet_sub_constMul hs.2.1 3 hLog hGLog 1 0 j (by simpa using hj) q hq
  have hindex : 2*(n : ℝ)*c^2 = 2*(n : ℝ)-1 := by
    rw [hc,mul_div_cancel₀ _ (by positivity : 2*(n : ℝ) ≠ 0)]
  let d := 1+alphaC c/(2*c^2)-alphaC c
  have hd0 : 0 ≤ d := by
    dsimp [d,alphaC]
    rw [show c^2*(c^2+1)/(2*c^2) = (c^2+1)/2 by
      field_simp [hcB.2.2]]
    nlinarith only [hcB.1,hcB.2.1,mul_nonneg (sq_nonneg c) (show 0 ≤ 1-c^2 by linarith [hcB.2.1])]
  have hQ1 : C1 ≤ Q := by dsimp [Q]; linarith
  have hQ2 : C2 ≤ Q := by dsimp [Q]; linarith
  have hQ3 : C3 ≤ Q := by dsimp [Q]; linarith
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have he1 : |partialV S E q| ≤ Q*T^(d+1/2)*W^(-(n : ℝ)) := by
    have H := (H1 uIn (cut hUI1) Ω r φ hs hd q hq).1
    change |partialV S E q| ≤ C1*T^(d+1/2)*|q.2|^(-(1 : ℝ)/2) at H
    rw [hY,← Real.rpow_mul hW.le,show 2*(n : ℝ)*(-(1 : ℝ)/2) = -(n : ℝ) by ring] at H
    exact H.trans (by gcongr)
  have he2 : |partialV S (partialV S E) q| ≤ Q*T^(c^2+1)*W^(1-4*(n : ℝ))+L := by
    have H := (H2 uIn (cut hUI2) Ω r φ hs hd q hq).2.2.1
    have eq := hlinear 2 (by norm_num)
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply,one_mul] at eq
    change partialV S (partialV S E) q = _ at eq
    rw [← eq] at H
    change |partialV S (partialV S E) q+Λ/2| ≤ C2*(T/|q.2|)^(c^2+1) at H
    have ep : 2*(n : ℝ)*(-(c^2+1)) = 1-4*(n : ℝ) := by
      linarith only [hindex]
    rw [hY,Real.div_rpow hT.le (Real.rpow_nonneg hW.le _)] at H
    simp only [div_eq_mul_inv] at H
    rw [← Real.rpow_neg (Real.rpow_nonneg hW.le _),← Real.rpow_mul hW.le,ep] at H
    have H' := (abs_sub (partialV S (partialV S E) q+Λ/2) (Λ/2)).trans
      (add_le_add H le_rfl)
    rw [add_sub_cancel_right,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at H'
    refine H'.trans (add_le_add ?_ (show |Λ|/2 ≤ L from le_rfl))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 (by positivity)) (by positivity)
  have he3 : |partialV S (partialV S (partialV S E)) q| ≤ Q*T^(c^2+1)*W^(1-6*(n : ℝ)) := by
    have H := (H3 uIn (cut hUI3) Ω r φ hs hd q hq).2.2
    have eq := hlinear 3 (by norm_num)
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply,one_mul] at eq
    change partialV S (partialV S (partialV S E)) q = _ at eq
    rw [← eq] at H
    change |partialV S (partialV S (partialV S E)) q| ≤ C3*T^(c^2+1)*|q.2|^(-c^2-2) at H
    have ep : 2*(n : ℝ)*(-c^2-2) = 1-6*(n : ℝ) := by linarith only [hindex]
    rw [hY,← Real.rpow_mul hW.le,ep] at H
    exact H.trans (by gcongr)
  have hEcalc := strip2Dt_backgroundNegativeTrace (F := e) n (by omega) hlr hs.2.1 hE hmap
    (fun _ _ => rfl) hV hV0
  have hEbound := strip2G_overlapLapseError hT hT1 hW hW1 hK (sq_nonneg c) hnR hd0
    (by dsimp [Q]; positivity) hL0 hcurve he1 he2 he3
  dsimp only at hEcalc hEbound
  refine ⟨?_,?_,?_⟩
  · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,hEcalc.1]
    exact hEbound.1.trans (mul_le_mul_of_nonneg_right
      (show B ≤ 5*B by linarith only [hB]) (by positivity))
  · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,hEcalc.2.1]
    exact hEbound.2.1.trans (mul_le_mul_of_nonneg_right
      (show 2*B ≤ 5*B by linarith only [hB]) (by positivity))
  · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,hEcalc.2.2]
    exact hEbound.2.2

end CriticalCollapse.RrChainD
