module

public import CriticalCollapse.Proofs.Upg277.FarSup
public import CriticalCollapse.Proofs.Upg277.ScalarForcingTame
public import CriticalCollapse.Proofs.Upg277.GeometryTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), actual far top inputs (619–622): all high sup and C1 remainder caps are affine
in the six pure top edge suprema. Every coefficient is chosen using
only the source lower jet caps, radius gap and lengths. The scalar
forcing and high lapse inputs are derived internally. -/
theorem c3Upg_far_top_inputs_low_uniform (r0 K J ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ B P : ℝ, 0 ≤ B ∧ 0 ≤ P ∧ ∀ (Λ u0 u1 v0 v1 : ℝ),
      |Λ| ≤ K → u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q ω (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ E : ℝ, 0 ≤ E →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true φ)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false φ)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true ω)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false ω)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true (pd Q true r))) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false (pd Q false r))) (u0,v)| ≤ E) →
      JetDist 3 Q φ (fun _ => 0) (C*(1+E)) ∧
      JetDist 3 Q ω (fun _ => 0) (C*(1+E)) ∧
      JetDist 4 Q r (fun _ => 0) (C*(1+E)) ∧
      JetDist 3 Q Ω (fun _ => 0) (C*(1+E)) ∧
      JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) (C*(1+E)) ∧
      JetDist 1 Q (radiusForcing Λ Ω r) (fun _ => 0) P ∧
      ∀ d : Bool,
        JetDist 0 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) P ∧
        JetDist 0 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) P ∧
        JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) (B*(1+E)) ∧
        JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) (B*(1+E)) := by
  obtain ⟨F,hF,hWave⟩ := c3Upg_scalarWaveForcing_tame_uniform r0 K hr0 hK
  obtain ⟨S,hS,hSup⟩ := c3Upg_far_sup_low_uniform r0 K J F ell hr0 hK hJ hF hell
  obtain ⟨P,hP,hLow⟩ := c3Upg_geometryForcing_low_uniform K J F hK hJ hF
  obtain ⟨D,hD,hRem⟩ := c3Upg_geometryRemainder_tame_uniform K J F hK hJ hF
  let O := J+4*J*S
  let V := F*(1+S)
  let C := 1+S+O+V
  let B := D*(1+C)
  have hO : 0 ≤ O := by dsimp [O]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hSC : S ≤ C := by dsimp [C]; linarith
  have hOC : O ≤ C := by dsimp [C]; linarith
  have hVC : V ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,B,P,by dsimp [B]; positivity,hP,?_⟩
  intro Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ Q ω hs bΩ br bp bw hr E hE eφU eφV eωU eωV erU erV
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hΩ := hs.2.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := hs.2.2.1.log (fun p hp => (hΩ p hp).ne')
  obtain ⟨bF,hFH⟩ := hWave Q hs.2.1 r φ cr cp br bp hr
  obtain ⟨bφ,bω,br4⟩ := hSup Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ hs bΩ br bp bw bF hr E hE
    eφU eφV eωU eωV erU erV
  have hmSC := mul_le_mul_of_nonneg_right hSC (by positivity : 0 ≤ 1+E)
  have bpH := bφ.mono hmSC
  have bwH := bω.mono hmSC
  have brH := br4.mono hmSC
  have bExp : JetDist 2 Q (fun p => Real.exp (ω p)) (fun _ => 0) J :=
    bΩ.congr (fun p hp => (Real.exp_log (hΩ p hp)).symm) (fun _ _ => rfl)
  have bExpH := c3Upg_exp_next_jet_tame hs.2.1 2 hJ (by positivity : 0 ≤ S*(1+E)) hJ cw bExp bω
    (fun p hp => by
      rw [Real.exp_log (hΩ p hp)]
      exact (le_abs_self _).trans (by simpa only [sub_zero] using bΩ.zero p hp))
  have bΩH : JetDist 3 Q Ω (fun _ => 0) (C*(1+E)) := by
    have hbound : J+2^2*J*(S*(1+E)) ≤ C*(1+E) := by
      have hm := mul_le_mul_of_nonneg_right hOC (by positivity : 0 ≤ 1+E)
      dsimp [O] at hm
      nlinarith [mul_nonneg hJ hE]
    exact (bExpH.mono hbound).congr (fun p hp => Real.exp_log (hΩ p hp)) (fun _ _ => rfl)
  have bFH : JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) (C*(1+E)) := by
    have hbound : F*(1+S*(1+E)) ≤ C*(1+E) := by
      have hm := mul_le_mul_of_nonneg_right hVC (by positivity : 0 ≤ 1+E)
      dsimp [V] at hm
      nlinarith [mul_nonneg hF hE]
    exact (hFH (S*(1+E)) (by positivity) bφ).mono hbound
  obtain ⟨bRad,bRem⟩ := hLow Λ Q hΛ hs.2.1 Ω r φ hs.2.2.1 cr cp hΩ hrad bΩ br bp bw bF
  have bRemH := hRem Λ Q hΛ hs.2.1 Ω r φ hs.2.2.1 cr cp hΩ hrad bΩ br bp bw bF
    (C*(1+E)) (by positivity) bΩH brH bpH bwH bFH
  have hbound : D*(1+C*(1+E)) ≤ B*(1+E) := by
    dsimp [B]
    nlinarith [mul_nonneg hD hE]
  refine ⟨bpH,bwH,brH,bΩH,bFH,bRad.lower,?_⟩
  intro d
  exact ⟨(bRem d).1,(bRem d).2,((bRemH d).1).mono hbound,((bRemH d).2).mono hbound⟩

end CriticalCollapse.Upg277
