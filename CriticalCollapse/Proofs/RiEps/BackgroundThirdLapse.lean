module

public import CriticalCollapse.Proofs.RiEps.BackgroundThirdScalar
public import CriticalCollapse.Proofs.RiEps.BackgroundLapseRadiusFirst
public import CriticalCollapse.Proofs.RiEps.CentreThirdJets
public import CriticalCollapse.Proofs.RiEps.LapsePureJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U8 on the background: the third incoming log-lapse
derivative is controlled by the centre jet and the commuted wave equation. -/
theorem background_thirdLapse_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
        |partialU D (partialU D (partialU D (fun q => Real.log (O q)))) p| ≤ C/|p.1|^3*|p.1/p.2| := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_lapseFirst_radiusSecond_registered hn hL hparam
  obtain ⟨US,hUS,S,hS,HS⟩ := background_secondU_registered hn hL hparam
  obtain ⟨UX,hUX,M,hM,HX⟩ := background_scalar_mixed_registered hn hL hparam
  obtain ⟨UT,hUT,T,hT,HT⟩ := background_mixedThird_registered hn hL hparam
  obtain ⟨UF,hUF,F,hF,HF⟩ := background_thirdScalar_registered hn hL hparam
  obtain ⟨UJ,hUJ,J,hJ,HJ⟩ := background_lapse_secondU_registered hn hL hparam
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let U0 := min UA (min UR (min US (min UX (min UT (min UF (min UJ P))))))
  let G := A+R+J
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hGA : A ≤ G := by dsimp [G]; linarith only [hR,hJ]
  have hGR : R ≤ G := by dsimp [G]; linarith only [hA,hJ]
  have hGJ : J ≤ G := by dsimp [G]; linarith only [hA,hR]
  obtain ⟨W,hW,HW⟩ := squaredLapse_pureU_weighted G hG
  let B := 1+A+S+M+T+F+W+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hS,hM,hT,hF,hW,abs_nonneg (L/2)]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hS,hM,hT,hF,hW,abs_nonneg (L/2)]
  have hBS : S ≤ B := by dsimp [B]; linarith only [hA,hM,hT,hF,hW,abs_nonneg (L/2)]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hA,hS,hT,hF,hW,abs_nonneg (L/2)]
  have hBT : T ≤ B := by dsimp [B]; linarith only [hA,hS,hM,hF,hW,abs_nonneg (L/2)]
  have hBF : F ≤ B := by dsimp [B]; linarith only [hA,hS,hM,hT,hW,abs_nonneg (L/2)]
  have hBW : W ≤ B := by dsimp [B]; linarith only [hA,hS,hM,hT,hF,abs_nonneg (L/2)]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hA,hS,hM,hT,hF,hW]
  obtain ⟨C,hC,H⟩ := lapse_thirdU_weighted B hB
  refine ⟨U0,⟨lt_min hUA (lt_min hUR.1 (lt_min hUS.1 (lt_min hUX.1 (lt_min hUT.1
    (lt_min hUF.1 (lt_min hUJ.1 hP)))))), (min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D p hp
  have liftU {U : ℝ} (hU : U0 ≤ U) : |uIn| ≤ U := hcut.trans hU
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,_,H2,_,_,_⟩ := HA c K uIn hparam huIn (liftU (min_le_left _ _)) O r f hs2 hd
  have HR' := HR uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HS' := HS uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HX' := HX uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HT' := HT uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HF' := HF uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HJ' := HJ uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK huIn (liftU (show U0 ≤ P by simp [U0,min_le_iff]))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hdiag (t : ℝ) (ht : (t,t) ∈ D) :
      UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t := by
    obtain ⟨a,b,hab,htT,hTD⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
    exact (uniqueDiffOn_Icc hab t ⟨htT.1,htT.2.2⟩).mono
      (fun s hm => hTD ⟨hm.1,le_rfl,hm.2⟩)
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpv := (hD0 hp).2
  have hpu := hp.2.1
  have hu1 : -p.1 ≤ 1 := by
    have hh := (liftU (min_le_left _ _)).trans hUA1
    rw [abs_of_neg huIn] at hh
    linarith only [hh,hp.1]
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hCen := logLapse_thirdU_centre_bound hs hd
    (fun t ht => (show (t,t) ∈ regionK (c^2) K uIn from ht).2.1) hdiag hcl hc1.le (hseg p.1 ⟨le_rfl,hp.2.2.1⟩)
  have hCen' := hCen.trans (div_le_div_of_nonneg_right hB1 (by positivity))
  rw [abs_of_neg hpu] at hCen'
  have hRect (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
      ∃ I J : Set ℝ, I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
        p.1 ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ D := by
    obtain ⟨I,J,hI,hJ,hN,hu,ht',hSub,_⟩ := background_transport_rectangles (sq_nonneg c) hd hp t ht
    exact ⟨I,J,hI,hJ,hN,hu,ht',hSub⟩
  have h := H hs hcl hBL hp.2.2.1 hpv hu1 hseg hRect hCen' (by
    intro t ht x
    let q : ℝ × ℝ := (p.1,t)
    have hq := hseg t ht
    have htv := ht.2.trans_lt hpv
    have hU := neg_pos.mpr hpu
    have hV := neg_pos.mpr htv
    have hxEq : |q.1/q.2| = x := by dsimp [q,x]; rw [abs_div,abs_of_neg hpu,abs_of_neg htv]
    have hx : 1 ≤ x := (one_le_div hV).2 (neg_le_neg ht.1)
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hlog : 0 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx]
    have hSize : 1+Real.log x ≤ x := by
      linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hOH,_,_⟩ := H0 q hq
    have hO : |O q| ≤ A*x^(c^2) := by
      rw [abs_of_pos (hs.2.2.2.2.2.1 q hq),← hxEq,abs_div]
      exact hOH
    have hL1 := (HR' q hq).1.trans (div_le_div_of_nonneg_right hGR (abs_nonneg _))
    have hL2 := (HJ' q hq).1
    rw [hxEq] at hL2
    have hL2' := hL2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGJ (sq_nonneg _)) hlog)
    have hOO := (HW hs.2.1 (hs.2.2.1.of_le (by norm_num)) hs.2.2.2.2.2.1 hq
      (abs_pos.mpr hpu.ne) hx (s := c^2) (hO.trans (by gcongr)) hL1 hL2').2
    have hOO' : |partialU D (partialU D O) q| ≤ B/|q.1|^2*x^2 := by
      have hpw : x^(c^2) ≤ x := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hc1.le
      calc
        _ ≤ W*x^(c^2)/|q.1|^2*(1+Real.log x) := hOO
        _ ≤ B*x/|q.1|^2*x := by gcongr
        _ = _ := by ring
    have hh := H2.2.1 q hq
    have hfw : |q.1*q.2|^(-(1:ℝ)/2) = 1/(-p.1)*x^(1/2:ℝ) := by
      rw [abs_mul,show |q.1| = -p.1 from abs_of_neg hpu,show |q.2| = -t from abs_of_neg htv,
        Real.mul_rpow hU.le hV.le,show (-(1:ℝ)/2) = -(1/2:ℝ) by ring]
      dsimp [x]
      rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv ((-p.1)^(1/2:ℝ)),← Real.rpow_neg hV.le,
        show 1/(-p.1)*((-p.1)^(1/2:ℝ)*(-t)^(-(1/2:ℝ))) =
          ((-p.1)^(-1:ℝ)*(-p.1)^(1/2:ℝ))*(-t)^(-(1/2:ℝ)) by rw [Real.rpow_neg_one]; ring,
        ← Real.rpow_add hU]
      norm_num
    have hfV : |partialV D f q| ≤ B/(-p.1)*x^(1/2:ℝ) := by
      calc
        _ ≤ A*|q.1*q.2|^(-(1:ℝ)/2) := hh.2.1
        _ = A/(-p.1)*x^(1/2:ℝ) := by rw [hfw]; ring
        _ ≤ _ := by gcongr
    have hqU : |q.1| = -p.1 := abs_of_neg hpu
    have hF1 := hh.1.trans (div_le_div_of_nonneg_right hBA (abs_nonneg _))
    have hF2 : |partialU D (partialU D f) q| ≤ B/|q.1|^2*|q.1/q.2|^(1/2:ℝ) := (HS' q hq).1.trans (by gcongr)
    have hFM : |partialU D (partialV D f) q| ≤ B/|q.1|^2*|q.1/q.2|^(1/2:ℝ) := (HX' q hq).trans (by gcongr)
    have hF3 : |partialU D (partialU D (partialU D f)) q| ≤ B/|q.1|^3*|q.1/q.2|^(3/2:ℝ) := (HF' q hq).trans (by gcongr)
    have hF3M : |partialU D (partialU D (partialV D f)) q| ≤ B/|q.1|^3*|q.1/q.2|^(3/2:ℝ) := (HT' q hq).trans (by gcongr)
    simpa only [hqU,hxEq] using
      (show |partialU D f q| ≤ B/|q.1| ∧
        |partialV D f q| ≤ B/(-p.1)*x^(1/2:ℝ) ∧
        |partialU D (partialU D f) q| ≤ B/|q.1|^2*|q.1/q.2|^(1/2:ℝ) ∧
        |partialU D (partialV D f) q| ≤ B/|q.1|^2*|q.1/q.2|^(1/2:ℝ) ∧
        |partialU D (partialU D (partialU D f)) q| ≤ B/|q.1|^3*|q.1/q.2|^(3/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) q| ≤ B/|q.1|^3*|q.1/q.2|^(3/2:ℝ) ∧
        |partialU D (partialU D O) q| ≤ B/|q.1|^2*x^2 from
        ⟨hF1,hfV,hF2,hFM,hF3,hF3M,hOO'⟩))
  rw [abs_div,abs_of_neg hpu,abs_of_neg hpv]
  simpa only [Prod.eta] using h

end CriticalCollapse.RiEps
