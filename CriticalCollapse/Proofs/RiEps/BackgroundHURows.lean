module

public import CriticalCollapse.Proofs.RiEps.BackgroundPureVRadius
public import CriticalCollapse.Proofs.RiEps.BackgroundFourthIncomingRadius
public import CriticalCollapse.Proofs.RiEps.BackgroundRadiusMixedFourth
public import CriticalCollapse.Proofs.RiEps.BackgroundGammaIncoming

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU on the background: the eleven incoming weight families and
the pure outgoing fourth-radius bound hold together on the entire
background strip under one coefficient and cone cutoff. -/
theorem background_HU_rows_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      let l := fun q => Real.log (O q)
      let g := fun q => O q/partialV D r q
      let h := fun q => Real.log (g q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |partialU D l p| ≤ C/u ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
        |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
        |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
        |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D h p| ≤ C/u ∧
        |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D h) p| ≤ C/(u*v) ∧
        |partialU D g p| ≤ C*X^(c^2)/u ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X
        ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/v^3 := by
  obtain ⟨_,_,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_lapseFirst_radiusSecond_registered hn hL hparam
  obtain ⟨US,hUS,S,hS,HS⟩ := background_secondU_registered hn hL hparam
  obtain ⟨UM,hUM,M,hM,HM⟩ := background_mixedThird_registered hn hL hparam
  obtain ⟨ULx,hULx,Lx,hLx,HLx⟩ := background_lapse_secondU_registered hn hL hparam
  obtain ⟨UT,hUT,T,hT,HT⟩ := background_radius_thirdU_registered hn hL hparam
  obtain ⟨UQ,hUQ,Q,hQ,HQ⟩ := background_radiusMixedFourth_registered hn hL hparam
  obtain ⟨UF,hUF,F,hF,HF⟩ := background_thirdScalar_registered hn hL hparam
  obtain ⟨UJ,hUJ,J,hJ,HJ⟩ := background_thirdLapse_registered hn hL hparam
  obtain ⟨UP,hUP,P,hP,HP⟩ := background_fourthIncomingRadius_registered hn hL hparam
  obtain ⟨UG,hUG,G,hG,HG⟩ := background_gammaLogIncoming_registered hn hL hparam
  obtain ⟨UI,hUI,I,hI,HI⟩ := background_gammaIncoming_registered hn hL hparam
  obtain ⟨UV,hUV,V,hV,HV⟩ := background_pureVRadius_registered hn hL hparam
  let U := min UR (min US (min UM (min ULx (min UT (min UQ (min UF (min UJ (min UP (min UG (min UI (UV)))))))))))
  let C := R+S+M+Lx+T+Q+F+J+P+G+I+V
  have hCR : R ≤ C := by dsimp [C]; linarith only [hS,hM,hLx,hT,hQ,hF,hJ,hP,hG,hI,hV]
  have hCS : S ≤ C := by dsimp [C]; linarith only [hR,hM,hLx,hT,hQ,hF,hJ,hP,hG,hI,hV]
  have hCM : M ≤ C := by dsimp [C]; linarith only [hR,hS,hLx,hT,hQ,hF,hJ,hP,hG,hI,hV]
  have hCLx : Lx ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hT,hQ,hF,hJ,hP,hG,hI,hV]
  have hCT : T ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hQ,hF,hJ,hP,hG,hI,hV]
  have hCQ : Q ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hF,hJ,hP,hG,hI,hV]
  have hCF : F ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hJ,hP,hG,hI,hV]
  have hCJ : J ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hF,hP,hG,hI,hV]
  have hCP : P ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hF,hJ,hG,hI,hV]
  have hCG : G ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hF,hJ,hP,hI,hV]
  have hCI : I ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hF,hJ,hP,hG,hV]
  have hCV : V ≤ C := by dsimp [C]; linarith only [hR,hS,hM,hLx,hT,hQ,hF,hJ,hP,hG,hI]
  refine ⟨U,⟨lt_min hUR.1 (lt_min hUS.1 (lt_min hUM.1 (lt_min hULx.1 (lt_min hUT.1 (lt_min hUQ.1 (lt_min hUF.1 (lt_min hUJ.1 (lt_min hUP.1 (lt_min hUG.1 (lt_min hUI.1 (hUV.1))))))))))),(min_le_left _ _).trans hUR.2⟩,C,by dsimp [C]; positivity,?_⟩
  intro uIn huIn hcut O r f hs hd D l g h p hp u v X
  have lift {Z : ℝ} (h : U ≤ Z) : |uIn| ≤ Z := hcut.trans h
  have HR' := HR uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HS' := HS uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HM' := HM uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HLx' := HLx uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HT' := HT uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HQ' := HQ uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HF' := HF uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HJ' := HJ uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HP' := HP uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HG' := HG uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HI' := HI uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp
  have HV' := HV uIn huIn (lift (by simp [U,min_le_iff])) O r f hs hd p hp

  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpu := hp.2.1
  have hpv := (hD0 hp).2
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hv : 0 < v := abs_pos.mpr hpv.ne
  have hx : 1 ≤ X := by
    change 1 ≤ |p.1/p.2|
    rw [abs_div,one_le_div (show 0 < |p.2| from hv),abs_of_neg hpu,abs_of_neg hpv]
    exact neg_le_neg hp.2.2.1
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hx]
  have hmin : 0 ≤ min (r p*X^(c^2)) u := le_min (mul_nonneg (hd.1 p hp).1 (by positivity)) hu.le
  exact ⟨HR'.1.trans (by gcongr),HR'.2.trans (by gcongr),
    HS'.1.trans (by gcongr),HM'.trans (by gcongr),HS'.2.trans (by gcongr),
    HLx'.1.trans (by gcongr),HLx'.2.trans (by gcongr),HT'.1.trans (by gcongr),
    HT'.2.trans (by gcongr),HQ'.1.trans (by gcongr),HQ'.2.trans (by gcongr),
    HF'.trans (by gcongr),HJ'.trans (by gcongr),HP'.trans (by gcongr),
    HG'.1.trans (by gcongr),HG'.2.1.trans (by gcongr),HG'.2.2.1.trans (by gcongr),
    HG'.2.2.2.trans (by gcongr),HI'.1.trans (by gcongr),HI'.2.1.trans (by gcongr),
    HI'.2.2.1.trans (by gcongr),HI'.2.2.2.trans (by gcongr),HV'.trans (by gcongr)⟩

end CriticalCollapse.RiEps
