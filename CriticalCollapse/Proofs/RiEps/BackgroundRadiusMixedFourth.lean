module

public import CriticalCollapse.Proofs.RiEps.BackgroundLapseRadiusFirst
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourthWeights
public import CriticalCollapse.Proofs.RiEps.LapsePureJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U6 on the background: the two remaining mixed fourth-radius
bounds follow from the registered outgoing estimates and the mixed lapse equation. -/
theorem background_radiusMixedFourth_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
        let X := |p.1/p.2|
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/|p.2| ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/|p.2| := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_lapseFirst_radiusSecond_registered hn hL hparam
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let U0 := min UA (min UR P)
  let Q := A^2+|L/2| * A*M
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := 1+A+M+|L/2|+|L/2| * A + A*(R+Q)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLA : 0 ≤ |L/2| * A := mul_nonneg (abs_nonneg _) hA.le
  have hARQ : 0 ≤ A*(R+Q) := mul_nonneg hA.le (add_nonneg hR.le hQ)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hM,abs_nonneg (L/2),hLA,hARQ]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hM,abs_nonneg (L/2),hLA,hARQ]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hA,abs_nonneg (L/2),hLA,hARQ]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hA,hM,hLA,hARQ]
  have hBLA : |L/2| * A ≤ B := by dsimp [B]; linarith only [hA,hM,abs_nonneg (L/2),hARQ]
  have hBQ : A*(R+Q) ≤ B := by dsimp [B]; linarith only [hA,hM,abs_nonneg (L/2),hLA]
  obtain ⟨C,hC,H⟩ := radius_mixedFourth_weighted B hB
  refine ⟨U0,⟨lt_min hUA (lt_min hUR.1 hP),(min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D p hp X
  have lift {U : ℝ} (h : U0 ≤ U) : |uIn| ≤ U := hcut.trans h
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,H1,H2,H3,_,_⟩ := HA c K uIn hparam huIn (lift (min_le_left _ _)) O r f hs2 hd
  have hlU := (HR uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp).1
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK huIn (lift (show U0 ≤ P by simp [U0,min_le_iff]))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpu := hp.2.1
  have hpv := (hD0 hp).2
  let u := |p.1|
  let v := |p.2|
  let a := X^(c^2)
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hv : 0 < v := abs_pos.mpr hpv.ne
  have hvu : v ≤ u := by dsimp [v,u]; rw [abs_of_neg hpu,abs_of_neg hpv]; exact neg_le_neg hp.2.2.1
  have hu1 : u ≤ 1 := by
    have hh := (lift (min_le_left _ _)).trans hUA1
    rw [abs_of_neg huIn] at hh
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hh,hp.1]
  have hxEq : X = u/v := abs_div _ _
  have hx := (one_le_div hv).2 hvu
  have hx1 : 1 ≤ X := hxEq.symm ▸ hx
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hgeom := (H2.1 p hp).1
  have hr0 := (hd.1 p hp).1
  have hrU : r p ≤ u := by
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hgeom.2.2.2.2.2.1,hpu,hpv]
  have hRu : |partialU D r p| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
    exact hgeom.2.2.2.1.trans (by norm_num)
  have hRv : |partialV D r p| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hgeom.1])]
    exact hgeom.2.1.trans (by norm_num)
  obtain ⟨_,hGeomUV,_,hGeomR,_⟩ := HM hp hu1 hr0 hrU
  change u*v*a ≤ M at hGeomUV
  change r p*u*a ≤ M at hGeomR
  let l := fun q => Real.log (O q)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hO0,_,_⟩ := H0 p hp
  have hO : |O p| ≤ A*a := by rw [abs_of_pos (hs.2.2.2.2.2.1 p hp),show a = (u/v)^(c^2) from congrArg (·^(c^2)) hxEq]; exact hO0
  have hOu : |partialU D O p| ≤ A*a/u := by
    rw [show a = (u/v)^(c^2) from congrArg (·^(c^2)) hxEq]
    exact (H1 p hp).2.2.2.2.2.2.2.2.2.2.1
  have hRuv : |partialU D (partialV D r) p| ≤ B*r p*a := by
    have he : partialU D (partialV D r) p = (L/2)*O p*r p := by
      linarith only [(hs.2.2.2.2.2.2 p hp).2.1]
    rw [he,abs_mul,abs_mul,abs_of_nonneg hr0]
    calc
      _ ≤ |L/2| * (A*a)*r p := by gcongr
      _ = (|L/2| * A)*r p*a := by ring
      _ ≤ _ := by gcongr
  have hRvv : |partialV D (partialV D r) p| ≤ B*r p*a*(u/v) := by
    have hh := (H2.2.1 p hp).2.2.2.2
    rw [← hxEq,Real.rpow_add (zero_lt_one.trans_le hx1),Real.rpow_one,hxEq] at hh
    exact hh.trans (by dsimp [a]; rw [hxEq]; rw [← mul_assoc]; gcongr)
  have hScale (j : ℕ) : u^(c^2)*v^(-c^2-(j:ℝ)) = a/v^j := by
    dsimp [a]
    rw [hxEq,Real.div_rpow hu.le hv.le,show -c^2-(j:ℝ) = -c^2+ -(j:ℝ) by ring,
      Real.rpow_add hv,Real.rpow_neg hv.le (c^2),Real.rpow_neg hv.le (j:ℝ),Real.rpow_natCast]
    ring
  have hOv : |partialV D O p| ≤ A*a/v := by
    have hh := (H2.2.1 p hp).2.2.2.1
    change _ ≤ A*u^(c^2)*v^(-c^2-1) at hh
    rw [mul_assoc,show u^(c^2)*v^(-c^2-1)=a/v by simpa using hScale 1,← mul_div_assoc] at hh
    exact hh
  have hOvv : |partialV D (partialV D O) p| ≤ A*a/v^2 := by
    have hh := (H3 p hp).2.2.2.2.1
    change _ ≤ A*u^(c^2)*v^(-c^2-2) at hh
    rw [mul_assoc,show u^(c^2)*v^(-c^2-2)=a/v^2 by simpa using hScale 2,← mul_div_assoc] at hh
    exact hh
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
  have hlUV : |partialU D (partialV D l) p| ≤ Q/(u*v) := by
    have he : partialU D (partialV D l) p = -(partialU D f p*partialV D f p)+(L/2)*O p := by
      have h := (hs.2.2.2.2.2.2 p hp).2.2.1
      linarith only [h]
    rw [he]
    calc
      _ ≤ |partialU D f p| * |partialV D f p| + |L/2| * |O p| := by
        simpa only [abs_neg,abs_mul] using abs_add_le (-(partialU D f p*partialV D f p)) ((L/2)*O p)
      _ ≤ (A/u)*(A/v)+|L/2| * (A*a) := by
        gcongr
        exact (H2.2.1 p hp).1
      _ ≤ (A/u)*(A/v)+|L/2| * (A*(M/(u*v))) := by
        gcongr
        exact (le_div_iff₀ (mul_pos hu hv)).2 (by rw [mul_comm]; exact hGeomUV)
      _ = Q/(u*v) := by dsimp [Q]; ring
  have hOuv : |partialU D (partialV D O) p| ≤ B*a/(u*v) := by
    have hl : ContDiffOn ℝ 2 l D :=
      (hs.2.2.1.of_le (by norm_num)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
    have hEq : EqOn (partialU D O) (fun q => O q*partialU D l q) D :=
      fun q hq => (squaredLapse_pureU_jets hs.2.1 (hs.2.2.1.of_le (by norm_num))
        hs.2.2.2.2.2.1 hq).1
    have he : partialU D (partialV D O) p =
        partialV D O p*partialU D l p+O p*partialU D (partialV D l) p := by
      rw [partialU_partialV_comm (hs.2.2.1.of_le (by norm_num)) hs.2.1 hp (hcl hp),
        partialV_congr hEq hp,
        partialV_mul (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp)
          (differentiableWithinAt_partialU hl hs.2.1 hp),
        ← partialU_partialV_comm hl hs.2.1 hp (hcl hp)]
    rw [he]
    calc
      _ ≤ |partialV D O p| * |partialU D l p| + |O p| * |partialU D (partialV D l) p| := by
        have hh := abs_add_le (partialV D O p*partialU D l p) (O p*partialU D (partialV D l) p)
        rw [abs_mul (partialV D O p),abs_mul (O p)] at hh
        exact hh
      _ ≤ (A*a/v)*(R/u)+(A*a)*(Q/(u*v)) := by gcongr
      _ = A*(R+Q)*a/(u*v) := by ring
      _ ≤ _ := by gcongr
  have h := H hs hcl hBL hp hu hv hvu ha hr0 hrU
    (hGeomR.trans hBM) (hRu.trans hB1) (hRv.trans hB1) hRuv hRvv
    (hO.trans (by gcongr)) (hOu.trans (by gcongr)) (hOv.trans (by gcongr)) hOuv
    (hOvv.trans (by gcongr))
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [← hxEq,Real.rpow_add (zero_lt_one.trans_le hx1),Real.rpow_one]
  dsimp [a]
  ring

end CriticalCollapse.RiEps
