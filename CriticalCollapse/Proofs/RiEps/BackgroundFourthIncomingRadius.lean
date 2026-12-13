module

public import CriticalCollapse.Proofs.RiEps.BackgroundThirdLapse
public import CriticalCollapse.Proofs.RiEps.RadiusPureFourthWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U9 on the background: twice differentiating the incoming
Raychaudhuri equation gives the fourth incoming radius estimate. -/
theorem background_fourthIncomingRadius_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
  obtain ⟨_,_,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_lapseFirst_radiusSecond_registered hn hL hparam
  obtain ⟨US,hUS,S,hS,HS⟩ := background_secondU_registered hn hL hparam
  obtain ⟨UT,hUT,T,hT,HT⟩ := background_radius_thirdU_registered hn hL hparam
  obtain ⟨UF,hUF,F,hF,HF⟩ := background_thirdScalar_registered hn hL hparam
  obtain ⟨UJ,hUJ,J,hJ,HJ⟩ := background_lapse_secondU_registered hn hL hparam
  obtain ⟨UV,hUV,V,hV,HV⟩ := background_thirdLapse_registered hn hL hparam
  let U0 := min UA (min UR (min US (min UT (min UF (min UJ UV)))))
  let B := 1+A+R+S+T+F+J+V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hR,hS,hT,hF,hJ,hV]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hR,hS,hT,hF,hJ,hV]
  have hBR : R ≤ B := by dsimp [B]; linarith only [hA,hS,hT,hF,hJ,hV]
  have hBS : S ≤ B := by dsimp [B]; linarith only [hA,hR,hT,hF,hJ,hV]
  have hBT : T ≤ B := by dsimp [B]; linarith only [hA,hR,hS,hF,hJ,hV]
  have hBF : F ≤ B := by dsimp [B]; linarith only [hA,hR,hS,hT,hJ,hV]
  have hBJ : J ≤ B := by dsimp [B]; linarith only [hA,hR,hS,hT,hF,hV]
  have hBV : V ≤ B := by dsimp [B]; linarith only [hA,hR,hS,hT,hF,hJ]
  obtain ⟨C,hC,H⟩ := radiusFourthU_weighted B hB
  refine ⟨U0,⟨lt_min hUA (lt_min hUR.1 (lt_min hUS.1 (lt_min hUT.1 (lt_min hUF.1
    (lt_min hUJ.1 hUV.1))))), (min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D p hp
  have liftU {U : ℝ} (hU : U0 ≤ U) : |uIn| ≤ U := hcut.trans hU
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨_,H1,H2,_,_,_⟩ := HA c K uIn hparam huIn (liftU (min_le_left _ _)) O r f hs2 hd
  have HR' := HR uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HS' := HS uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HT' := HT uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HF' := HF uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HJ' := HJ uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HV' := HV uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd p hp
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpv := (hD0 hp).2
  have hpu := hp.2.1
  let u := |p.1|
  let x := |p.1/p.2|
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hu1 : u ≤ 1 := by
    have hh := (liftU (min_le_left _ _)).trans hUA1
    rw [abs_of_neg huIn] at hh
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hh,hp.1]
  have hx : 1 ≤ x := by
    dsimp [x]
    rw [abs_div,one_le_div (abs_pos.mpr hpv.ne),abs_of_neg hpu,abs_of_neg hpv]
    exact neg_le_neg hp.2.2.1
  have hx0 := zero_le_one.trans hx
  have hlog : 1+Real.log x ≤ x := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]
  have hlog0 : 0 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx]
  have hgeom := (H2.1 p hp).1
  have hr0 := (hd.1 p hp).1
  have hrU : r p ≤ u := by
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hgeom.2.2.2.2.2.1,hpu,hpv]
  have hr1 : |partialU D r p| ≤ B := by
    rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
    exact hgeom.2.2.2.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
  have hr2 : |partialU D (partialU D r) p| ≤ B*u :=
    ((H1 p hp).2.2.2.2.2.2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hBA hu.le)
  have hr3 : |partialU D (partialU D (partialU D r)) p| ≤ B*x :=
    HT'.1.trans ((mul_le_mul_of_nonneg_left hlog hT.le).trans (mul_le_mul_of_nonneg_right hBT hx0))
  have hl2 : |partialU D (partialU D (fun q => Real.log (O q))) p| ≤ B/u^2*x :=
    HJ'.1.trans (mul_le_mul (div_le_div_of_nonneg_right hBJ (sq_nonneg u)) hlog hlog0 (by positivity))
  exact H hs hp hu hu1 hx hr0 hrU hr1 hr2 hr3
    (((H2.2.1 p hp).1).trans (by gcongr)) (HS'.1.trans (by gcongr)) (HF'.trans (by gcongr))
    (HR'.1.trans (by gcongr)) hl2 (HV'.trans (by gcongr))

end CriticalCollapse.RiEps
