module

public import CriticalCollapse.Proofs.Ria279.SourceCentre
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node RIB-LAPSE2, centre identity (RI-GAPS-B L173–179):
the second outgoing log-lapse difference equals -Lambda/2 on Gamma.
The proof differentiates the vanishing first log-lapse jet along Gamma
using only C2 regularity on Region I. -/
theorem ribLapse2_centre_source {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → partialV D (partialV D (logLapseError Ω c)) (t,t) = -Λ/2 := by
  intro D
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hL : ContDiffOn ℝ 2 (logLapseError Ω c) D := hlog.sub hlogG
  have hzero (t : ℝ) (ht : (t,t) ∈ D) : partialV D (logLapseError Ω c) (t,t) = 0 := by
    obtain ⟨_,_,_,_,_,_,hg0,_,_,hgv⟩ := garfExact_centre c t ht.2.1
    have eV := Model2.partialV_subset hD0 hs.2.1 ht
      (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 ht))
    rw [show partialV D (logLapseError Ω c) (t,t) = _ from
      partialV_sub (hs.2.1 _ ht) (hlog.differentiableOn (by norm_num) _ ht)
        (hlogG.differentiableOn (by norm_num) _ ht),
      GT03.partialV_log (hs.2.1 _ ht) (hs.2.2.1.differentiableOn (by norm_num) _ ht)
        (hs.2.2.2.2.2.1 _ ht).ne',
      GT03.partialV_log (hs.2.1 _ ht) (hG.2.2.1.differentiableOn (by norm_num) _ ht)
        (hG.2.2.2.2.2.1 _ ht).ne',
      (hΓ t ht).2.2.1,(hΓ t ht).2.2.2.1,eV,hg0,hgv]
    norm_num
  intro t ht
  obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
    (show t ∈ Ico uIn 0 from ⟨ht.1,ht.2.1⟩)
  have hd (s : ℝ) (hsI : s ∈ Icc t b) : (s,s) ∈ D := by
    simpa using htube s hsI 0 ⟨le_rfl,hh.le⟩
  have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t :=
    (uniqueDiffOn_Icc htb t ⟨le_rfl,htb.le⟩).mono hd
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0)
    (differentiableWithinAt_partialV hL hs.2.1 ht) hzero hdg (hs.2.1 _ ht) ht
  have hj := (regionI_scalarJets_of_p1 hK huIn hP1 hs hdata).1 t ht
  have hQ := rr63aC1_lapseWave (c := c) hs hD0 ht
  rw [hj.1,hj.2.1,(hΓ t ht).2.2.1] at hQ
  linarith only [htan,hQ]

end CriticalCollapse.Ria279
