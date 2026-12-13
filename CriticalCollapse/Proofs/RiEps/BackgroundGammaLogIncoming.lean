module

public import CriticalCollapse.Proofs.RiEps.BackgroundThirdLapse
public import CriticalCollapse.Proofs.RiEps.BackgroundGammaFirstRegistered
public import CriticalCollapse.Proofs.RiEps.GammaLogUWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U10 on the background: all four incoming logarithmic
gamma rows follow from the already derived background lapse estimates. -/
theorem background_gammaLogIncoming_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      let g := fun q => Real.log (O q/partialV D r q)
      ∀ p ∈ D,
        |partialU D g p| ≤ C/|p.1| ∧
        |partialU D (partialU D g) p| ≤ C/|p.1|^2*(1+Real.log |p.1/p.2|) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C/|p.1|^3*|p.1/p.2| ∧
        |partialU D (partialV D g) p| ≤ C/(|p.1| * |p.2|) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_lapseFirst_radiusSecond_registered hn hL hparam
  obtain ⟨UJ,hUJ,J,hJ,HJ⟩ := background_lapse_secondU_registered hn hL hparam
  obtain ⟨UT,hUT,T,hT,HT⟩ := background_thirdLapse_registered hn hL hparam
  obtain ⟨UG,hUG,G,hG,HG⟩ := background_gamma_first_registered hn hL hparam
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let U0 := min UA (min UR (min UJ (min UT (min UG P))))
  let e := 1-c^2
  have he : 0 < e := sub_pos.mpr hc1
  let Q := A^2+|L/2| * A*M
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := 1+A+M+R+J+T+G+e⁻¹+Q+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hei : 0 ≤ e⁻¹ := inv_nonneg.mpr he.le
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hT,hG,hei,hQ,abs_nonneg (L/2)]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hM,hR,hJ,hT,hG,hei,hQ,abs_nonneg (L/2)]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hA,hR,hJ,hT,hG,hei,hQ,abs_nonneg (L/2)]
  have hBR : R ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hT,hG,hei,hQ,abs_nonneg (L/2)]
  have hBJ : J ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hT,hG,hei,hQ,abs_nonneg (L/2)]
  have hBT : T ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hG,hei,hQ,abs_nonneg (L/2)]
  have hBG : G ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hT,hei,hQ,abs_nonneg (L/2)]
  have hBE : e⁻¹ ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hT,hG,hQ,abs_nonneg (L/2)]
  have hBQ : Q ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hT,hG,hei,abs_nonneg (L/2)]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hA,hM,hR,hJ,hT,hG,hei,hQ]
  obtain ⟨C,hC,H⟩ := gamma_logU_weighted B hB
  refine ⟨U0,⟨lt_min hUA (lt_min hUR.1 (lt_min hUJ.1 (lt_min hUT.1 (lt_min hUG.1 hP)))),
    (min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D g p hp
  have lift {U : ℝ} (h : U0 ≤ U) : |uIn| ≤ U := hcut.trans h
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,H1,H2,_,_,_⟩ := HA c K uIn hparam huIn (lift (min_le_left _ _)) O r f hs2 hd
  have HR' := HR uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HJ' := HJ uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HT' := HT uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HG' := HG uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK huIn (lift (show U0 ≤ P by simp [U0,min_le_iff]))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpu := hp.2.1
  have hpv := (hD0 hp).2
  let u := |p.1|
  let v := |p.2|
  let x := |p.1/p.2|
  let a := x^(c^2)
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hv : 0 < v := abs_pos.mpr hpv.ne
  have hvu : v ≤ u := by dsimp [v,u]; rw [abs_of_neg hpu,abs_of_neg hpv]; exact neg_le_neg hp.2.2.1
  have hu1 : u ≤ 1 := by
    have hh := (lift (min_le_left _ _)).trans hUA1
    rw [abs_of_neg huIn] at hh
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hh,hp.1]
  have hxEq : x = u/v := abs_div _ _
  have hx : 1 ≤ x := hxEq.symm ▸ (one_le_div hv).2 hvu
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hx0 := zero_le_one.trans hx
  have hPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (H2.1 q hq).1.1
  have hgeom := (H2.1 p hp).1
  have hr0 := (hd.1 p hp).1
  have hrU : r p ≤ u := by
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hgeom.2.2.2.2.2.1,hpu,hpv]
  have hRu : |partialU D r p| ≤ B := by
    rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
    exact hgeom.2.2.2.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
  have hRv : |partialV D r p| ≤ B := by
    rw [abs_of_pos (hPos p hp)]
    exact hgeom.2.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
  obtain ⟨hGeomU,hGeomUV,_,hGeomR,_⟩ := HM hp hu1 hr0 hrU
  have hh := one_add_log_le_rpow hx he (show e ≤ 1 by dsimp [e]; linarith only [sq_nonneg c])
  have hlog : 0 ≤ 1+Real.log x := by linarith only [Real.log_nonneg hx]
  have hAbs : a*(1+Real.log x) ≤ B*x := by
    calc
      _ ≤ a*(e⁻¹*x^e) := mul_le_mul_of_nonneg_left hh ha
      _ = e⁻¹*x := by
        dsimp [a]
        rw [mul_left_comm,← Real.rpow_add (zero_lt_one.trans_le hx),show c^2+e = 1 by dsimp [e]; ring,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBE hx0
  let l := fun q => Real.log (O q)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hO0,_,_⟩ := H0 p hp
  have hO : |O p| ≤ A*a := by
    rw [abs_of_pos (hs.2.2.2.2.2.1 p hp),show a = (u/v)^(c^2) from congrArg (·^(c^2)) hxEq]
    exact hO0
  have hfV : |partialV D f p| ≤ A/v := by
    have h := (H2.2.1 p hp).2.1
    rw [abs_mul,Real.mul_rpow hu.le hv.le] at h
    calc
      _ ≤ A*(u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)) := h
      _ ≤ A*(v^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hv hvu (by norm_num : (-(1:ℝ)/2) ≤ 0))
            (Real.rpow_nonneg hv.le _)) hA.le
      _ = A/v := by rw [← Real.rpow_add hv]; norm_num [Real.rpow_neg_one,div_eq_mul_inv]
  have hMix : |partialU D (partialV D l) p| ≤ B/(u*v) := by
    have hEq : partialU D (partialV D l) p = -(partialU D f p*partialV D f p)+(L/2)*O p := by
      linarith only [(hs.2.2.2.2.2.2 p hp).2.2.1]
    have haM : a ≤ M/(u*v) := (le_div_iff₀ (mul_pos hu hv)).2 (by rw [mul_comm]; exact hGeomUV)
    rw [hEq]
    calc
      _ ≤ |partialU D f p| * |partialV D f p| + |L/2| * |O p| := by
        simpa only [abs_neg,abs_mul] using abs_add_le (-(partialU D f p*partialV D f p)) ((L/2)*O p)
      _ ≤ (A/u)*(A/v)+|L/2| * (A*a) := by gcongr; exact (H2.2.1 p hp).1
      _ ≤ (A/u)*(A/v)+|L/2| * (A*(M/(u*v))) := by gcongr
      _ = Q/(u*v) := by dsimp [Q]; ring
      _ ≤ _ := by gcongr
  have hruu : |partialU D (partialU D r) p| ≤ B*u :=
    ((H1 p hp).2.2.2.2.2.2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hBA hu.le)
  exact H hs hcl hPos hBL hp hu hu1 hv hvu hx ha hr0 hrU
    (hGeomR.trans hBM) (by rw [mul_comm]; exact hGeomU.trans hBM) hAbs
    (HG'.1.trans (by gcongr)) (HG'.2.2.1.trans (by gcongr)) hRu hRv hruu
    (HR'.1.trans (by gcongr)) (HJ'.1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBJ (sq_nonneg u)) hlog)) (HT'.trans (by gcongr)) hMix

end CriticalCollapse.RiEps
