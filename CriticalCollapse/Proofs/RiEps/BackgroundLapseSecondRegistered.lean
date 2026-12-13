module

public import CriticalCollapse.Proofs.RiEps.BackgroundScalarMixedRegistered
public import CriticalCollapse.Proofs.RiEps.LapseCentreJets
public import CriticalCollapse.Proofs.RiEps.LapseCommutation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276 CentreExt

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §§3.5,4.3):
the second-u background logarithmic lapse and its outgoing derivative
follow from landed RR-63A-U, differentiated scalar transport and the
primitive centre datum. The centre jet and its one-sided diagonal
geometry are derived inside the proof. Constants precede the cone and
fields; their scope here is n,Lambda,c,K in the compact parameter box. -/
theorem background_lapse_secondU_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      let L := fun q => Real.log (O q)
      ∀ p ∈ D,
      |partialU D (partialU D L) p| ≤ C/|p.1|^2*(1+Real.log |p.1/p.2|) ∧
      |partialU D (partialU D (partialV D L)) p| ≤ C/(|p.1|^2*|p.2|) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have hh := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [hh]
  obtain ⟨Bg,hBg,Hgeo⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨Us,hUs,Cs,hCs,HS⟩ := background_secondU_registered hn hLambda hparam
  obtain ⟨Um,hUm,Cm,hCm,HM⟩ := background_scalar_mixed_registered hn hLambda hparam
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min (min UB BT) (min Us Um)
  have hU01 : U0 ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hUB1
  let B := 2+BB+Cs+Cm+Bg+|Lambda/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBBb : BB ≤ B := by dsimp [B]; linarith only [hCs,hCm,hBg,abs_nonneg (Lambda/2)]
  have hCsb : Cs ≤ B := by dsimp [B]; linarith only [hBB,hCm,hBg,abs_nonneg (Lambda/2)]
  have hCmb : Cm ≤ B := by dsimp [B]; linarith only [hBB,hCs,hBg,abs_nonneg (Lambda/2)]
  have hBgb : Bg ≤ B := by dsimp [B]; linarith only [hBB,hCs,hCm,abs_nonneg (Lambda/2)]
  have hlB : |Lambda/2| ≤ B := by dsimp [B]; linarith only [hBB,hCs,hCm,hBg]
  have hcentreB : 1/4+|Lambda/2| ≤ B := by dsimp [B]; linarith only [hBB,hCs,hCm,hBg]
  obtain ⟨C,hC,H⟩ := lapse_secondU_weighted B hB
  refine ⟨U0,⟨lt_min (lt_min hUB hBT) (lt_min hUs.1 hUm.1),hU01⟩,C,hC,?_⟩
  intro uIn huIn hcut O r phi hs hd D L p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hcutB : |uIn| ≤ UB := hcut.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcutT : |uIn| ≤ BT := hcut.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcutS : |uIn| ≤ Us := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcutM : |uIn| ≤ Um := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn hcutT
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  obtain ⟨_H0,H1,H2,_HBG2,_HBG3,_HBGM⟩ := HB c K uIn hparam huIn hcutB O r phi hs2 hd
  clear HB _H0 _HBG2 _HBG3 _HBGM
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hv : p.2 < 0 := (hD0 hp).2
  have hu : p.1 < 0 := hp.2.1
  have hU : 0 < -p.1 := neg_pos.mpr hu
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hU01
    linarith only [hp.1,hh]
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hpc : (p.1,p.1) ∈ D := hseg p.1 ⟨le_rfl,hp.2.2.1⟩
  have hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} p.1 := by
    obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (p.1,p.1) hpc
    apply (uniqueDiffOn_Icc hab p.1 ⟨hpT.1,hpT.2.2⟩).mono
    intro s hsm
    exact hTR ⟨hsm.1,le_rfl,hsm.2⟩
  have hcentre : |partialU D (partialU D L) (p.1,p.1)| ≤ B/(-p.1)^2 := by
    rw [logLapse_secondU_centre_logData hs2 hd hpc hu hdiag (hclosure hpc)]
    calc
      _ ≤ c^2/(4*p.1^2)+|Lambda/2| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ c^2/(4*p.1^2))])
      _ ≤ 1/(4*p.1^2)+|Lambda/2| := by gcongr
      _ ≤ (1/4+|Lambda/2|)/(-p.1)^2 := by
        have hh : (-p.1)^2 ≤ 1 := by rw [← abs_of_neg hu]; nlinarith only [hU1,abs_nonneg p.1]
        have hl : |Lambda/2| ≤ |Lambda/2|/(-p.1)^2 :=
          (le_div_iff₀ (sq_pos_of_pos hU)).2 (by nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (Lambda/2))])
        have heq : 1/(4*p.1^2) = (1/4)/(-p.1)^2 := by ring
        rw [heq,add_div]
        exact add_le_add le_rfl hl
      _ ≤ _ := by gcongr
  have hrows (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      let X := (-p.1)/(-t)
      |partialU D phi (p.1,t)| ≤ B/(-p.1) ∧
      |partialV D phi (p.1,t)| ≤ B/(-p.1)*X^(1/2:ℝ) ∧
      |partialU D (partialU D phi) (p.1,t)| ≤ B/(-p.1)^2*X^(1/2:ℝ) ∧
      |partialU D (partialV D phi) (p.1,t)| ≤ B/(-p.1)^2*X^(1/2:ℝ) ∧
      ∃ A : ℝ, A*(-p.1)^2 ≤ B*X ∧ |partialU D O (p.1,t)| ≤ B*A/(-p.1) := by
    intro X
    have hqt := hseg t ht
    have htneg : t < 0 := ht.2.trans_lt hv
    have htpos : 0 < |t| := abs_pos.mpr htneg.ne
    have hratio : |p.1/t| = X := by dsimp [X]; rw [abs_div,abs_of_neg hu,abs_of_neg htneg]
    have hX : 1 ≤ X := (one_le_div (neg_pos.mpr htneg)).2 (by linarith only [ht.1])
    have hgeometry := (H2.1 (p.1,t) hqt).1
    have hr0 : 0 ≤ r (p.1,t) := (hd.1 _ hqt).1
    have hrU : r (p.1,t) ≤ |p.1| := by
      have hh := hgeometry.2.2.2.2.2.1
      rw [abs_of_neg hu]
      linarith only [hh,htneg,hu]
    have hscale := (Hgeo hqt hU1 hr0 hrU).1
    have hpu := (H2.2.1 (p.1,t) hqt).1
    have hpv := (H2.2.1 (p.1,t) hqt).2.1
    have hsU := (HS uIn huIn hcutS O r phi hs hd (p.1,t) hqt).1
    have hsM := HM uIn huIn hcutM O r phi hs hd (p.1,t) hqt
    have hOu := (H1 (p.1,t) hqt).2.2.2.2.2.2.2.2.2.2.1
    have hw : |p.1*t|^(-(1:ℝ)/2) = (-p.1)⁻¹*X^(1/2:ℝ) := by
      rw [abs_mul,← hratio,abs_div,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg t),Real.div_rpow (abs_nonneg p.1) (abs_nonneg t),
        div_eq_mul_inv (|p.1|^(1/2:ℝ)) (|t|^(1/2:ℝ)),← Real.rpow_neg htpos.le,
        abs_of_neg hu,← Real.rpow_neg_one,← mul_assoc,← Real.rpow_add hU]
      norm_num
    rw [hw] at hpv
    rw [hratio,abs_of_neg hu] at hsU hsM hscale
    rw [abs_of_neg hu] at hpu
    have hOu' : |partialU D O (p.1,t)| ≤ BB*X^(c^2)/(-p.1) := by
      simpa only [abs_of_neg hu,abs_of_neg htneg,hratio,X] using hOu
    refine ⟨hpu.trans (by gcongr),?_,hsU.trans (by gcongr),hsM.trans (by gcongr),X^(c^2),?_,hOu'.trans (by gcongr)⟩
    · calc
        _ ≤ BB*((-p.1)⁻¹*X^(1/2:ℝ)) := hpv
        _ = BB/(-p.1)*X^(1/2:ℝ) := by ring
        _ ≤ _ := by gcongr
    · calc
        _ = (-p.1)^2*X^(c^2) := by ring
        _ ≤ Bg := hscale
        _ ≤ B*X := hBgb.trans (le_mul_of_one_le_right hB hX)
  have result := H hs hclosure hlB hp.2.2.1 hv hseg hcentre hrows
  simpa only [abs_of_neg hu,abs_of_neg hv,abs_div,neg_div_neg_eq] using result

end CriticalCollapse.RiEps
