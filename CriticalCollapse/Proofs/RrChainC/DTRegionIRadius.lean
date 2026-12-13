module

public import CriticalCollapse.Proofs.RrChainC.DTBackgroundTrace
public import CriticalCollapse.Proofs.RrChainC.DTOverlapRadius
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.Ria279.LapseRadius
public import CriticalCollapse.Proofs.Ria279.C3ParentFive

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull Ria279 Ri211 Riabc272

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1; source L.1148,
L.1196,L.1242): actual first, second and third outgoing radius jets on
the Region I portion of the background cone. Every quantitative estimate
is derived from landed Region I results and the literal chart identity.
The coefficient and cutoff precede the cone, interval, fields and point. -/
theorem strip2Dt_regionIRadius (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (F : ℝ → ℝ), left < right →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, F V = r (u,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right, V < 0 →
        |derivWithin F (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-1) ∧
        |derivWithin (derivWithin F (Icc left right)) (Icc left right) V| ≤
          C*|V|^(2*(n : ℝ)-2) ∧
        |derivWithin (derivWithin (derivWithin F (Icc left right))
          (Icc left right)) (Icc left right) V| ≤ C*|V|^(2*(n : ℝ)-3) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  let K := (4 : ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  obtain ⟨Q2,hQ2,U2,hU2,H2⟩ := mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨Q3,hQ3,U3,hU3,H3⟩ := mainPropositionRegionI_c3_rBound5 c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := RrChainA.rr651_originalRegionWeights n hn Λ hΛ
  let A := 1+Q2+Q3+C1
  have hA : 0 < A := by dsimp [A]; linarith only [hQ2,hQ3,hC1]
  have hQ2A : Q2 ≤ A := by dsimp [A]; linarith only [hQ3,hC1]
  have hQ3A : Q3 ≤ A := by dsimp [A]; linarith only [hQ2,hC1]
  have hA1 : 1 ≤ A := by dsimp [A]; linarith only [hQ2,hQ3,hC1]
  have hindex : 2*(n : ℝ)*c^2 = 2*(n : ℝ)-1 := by
    rw [hc,mul_div_cancel₀ _ (by positivity : 2*(n : ℝ) ≠ 0)]
  obtain ⟨C,hC,HB⟩ := strip2Dt_overlapRadiusBounds hA hK (sq_nonneg c)
    hcB.2.1.le (by exact_mod_cast hn) hindex
  let U := min 1 (min U1 (min U2 (min U3 (bootstrapThreshold Λ (c^2) K))))
  have hUb : 0 < bootstrapThreshold Λ (c^2) K :=
    riaBc_threshold_positive hΛ hcB.1 hcB.2.1 hK
  have hU : 0 < U := lt_min (by norm_num) (lt_min hU1 (lt_min hU2 (lt_min hU3 hUb)))
  have hUU1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUU2 : U ≤ U2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUU3 : U ≤ U3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUUb : U ≤ bootstrapThreshold Λ (c^2) K := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn Ω r φ hSol hData u left right F hlr hmap hdata V hV hV0
  have hi1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith only [huIn.1,hUU1],huIn.2⟩
  have hi2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith only [huIn.1,hUU2],huIn.2⟩
  have hi3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith only [huIn.1,hUU3],huIn.2⟩
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUUb]
  have hgeo := mainPropositionRegionI_geometry7 hΛ hcB.1 hcB.2.1 huIn.2 hcut hSol hData
  have hp := hmap V hV
  have hu0 : u < 0 := hp.2.1
  have hT : 0 < |u| := abs_pos.mpr hu0.ne
  have hT1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hp.1,huIn.1,min_le_left (1 : ℝ) (min U1 (min U2 (min U3 (bootstrapThreshold Λ (c^2) K))))]
  have hW : 0 < |V| := abs_pos.mpr hV0.ne
  have hv : inverseOutgoingChart n V < 0 := by
    unfold inverseOutgoingChart
    exact neg_neg_of_pos (pow_pos (neg_pos.mpr hV0) _)
  have hY : |inverseOutgoingChart n V| = |V|^(2*(n : ℝ)) := by
    rw [inverseOutgoingChart,abs_neg,abs_of_pos (pow_pos (neg_pos.mpr hV0) _),abs_of_neg hV0]
    rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,Real.rpow_natCast]
  have hcurve : K*|u|^(c^2+2) ≤ |V|^(2*(n : ℝ)) := by
    have hpK := hp
    rw [regionI_eq_regionK (by linarith only [hcB.1] : 0 < c^2)] at hpK
    rw [← hY,abs_of_neg hv]
    change K*|u|^(c^2+2) ≤ -inverseOutgoingChart n V
    linarith only [hpK.2.2.2]
  obtain ⟨_,_,_,_,rlo,rhi,_,_,_,_⟩ := hgeo.2 _ hp
  have hr0 : 0 ≤ r (u,inverseOutgoingChart n V) := (hData.1 _ hp).1
  have hrT : r (u,inverseOutgoingChart n V) ≤ |u| := by
    dsimp only at rhi
    have := abs_nonneg (inverseOutgoingChart n V)
    linarith only [rhi,this,hT.le]
  have hr1 : |partialV (regionI c Λ uIn) r (u,inverseOutgoingChart n V)| ≤ A := by
    obtain ⟨lo,hi⟩ := (H1 c hc uIn hi1 Ω r φ hSol hData _ hp).1
    rw [abs_of_nonneg (by linarith only [lo])]
    exact hi.trans ((by norm_num : (3/4 : ℝ) ≤ 1).trans hA1)
  have hr2 : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) r)
      (u,inverseOutgoingChart n V)| ≤ A*|u|^(c^2+2)*|V|^(-2*(n : ℝ)*(c^2+1)) := by
    have H := (H2 uIn hi2 Ω r φ hSol hData _ hp).2.2.2.2.2.1
    have hpower : |u| *(|u|/|inverseOutgoingChart n V|)^(c^2+1) =
        |u|^(c^2+2)*|V|^(-2*(n : ℝ)*(c^2+1)) := by
      rw [hY,Real.div_rpow hT.le (by positivity),div_eq_mul_inv,
        ← Real.rpow_neg (by positivity),← Real.rpow_mul hW.le]
      calc
        _ = (|u|^(1 : ℝ)*|u|^(c^2+1))*|V|^(2*(n : ℝ)*(-(c^2+1))) := by
          rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hT]; congr 1 <;> ring
    calc
      _ ≤ Q2*r (u,inverseOutgoingChart n V)*(|u|/|inverseOutgoingChart n V|)^(c^2+1) := H
      _ ≤ A*|u| *(|u|/|inverseOutgoingChart n V|)^(c^2+1) := by gcongr
      _ = _ := by rw [mul_assoc,hpower]; ring
  have hr3 : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn)
      (partialV (regionI c Λ uIn) r)) (u,inverseOutgoingChart n V)| ≤
      A*|u|^(c^2+2)*|V|^(-2*(n : ℝ)*(c^2+2)) := by
    have H := H3 uIn hi3 Ω r φ hSol hData _ hp
    rw [hY,← Real.rpow_mul hW.le] at H
    have he : (2*(n : ℝ))*(-c^2-2) = -2*(n : ℝ)*(c^2+2) := by ring
    rw [he] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ3A (by positivity)) (by positivity))
  have bounds := HB |u| |V| _ _ _ hT hT1 hW hcurve hr1 hr2 hr3
  have jets := strip2Dt_backgroundPowerTrace n hlr hSol.2.1 hSol.2.2.2.1 hmap hdata V hV
  dsimp only at jets
  have hn1 : 1 ≤ 2*n := by omega
  have hn2 : 2 ≤ 2*n := by omega
  have hn3 : 3 ≤ 2*n := by omega
  have cast (k : ℕ) (hk : k ≤ 2*n) : ((2*n-k : ℕ) : ℝ) = 2*(n : ℝ)-(k : ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  have hj := outgoingJacobian_sourceFormula n hV0
  rw [cast 1 hn1] at hj
  norm_num only [Nat.cast_one] at hj
  rw [jets.1,jets.2.1,jets.2.2,hj]
  have e1 : -((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*(-V)^(2*n-2) =
      -(2*(n : ℝ)*(2*(n : ℝ)-1)*|V|^(2*(n : ℝ)-2)) := by
    rw [← Real.rpow_natCast,cast 2 hn2,cast 1 hn1,abs_of_neg hV0]
    push_cast
    ring
  have e2 : ((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*((2*n-2 : ℕ) : ℝ)*(-V)^(2*n-3) =
      2*(n : ℝ)*(2*(n : ℝ)-1)*(2*(n : ℝ)-2)*|V|^(2*(n : ℝ)-3) := by
    rw [← Real.rpow_natCast,cast 3 hn3,cast 2 hn2,cast 1 hn1,abs_of_neg hV0]
    push_cast
    rfl
  rw [e1,e2]
  simpa only [mul_neg,neg_mul,sub_eq_add_neg] using bounds

end CriticalCollapse.RrChainC
