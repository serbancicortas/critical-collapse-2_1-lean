module

public import CriticalCollapse.Proofs.RiEps.CentreGeometry
public import CriticalCollapse.Proofs.RiEps.PowerTransport
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.Riasm275.MetricBridge

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U1–U2 on the background: the logarithmic first incoming
lapse bound and both incoming second-radius bounds, including the
radius gain obtained by transport from the normalized centre. -/
theorem background_lapseFirst_radiusSecond_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
        |partialU D (fun q => Real.log (O q)) p| ≤ C/|p.1| ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*|p.1/p.2|^(c^2)) |p.1| := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  obtain ⟨_,_,A,hA,U,hU,hU1,H⟩ := Ria279.rr63aU_estimates7 hn hL
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let B := 1+A+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBA : A ≤ B := by dsimp [B]; linarith only [abs_nonneg (L/2)]
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [abs_nonneg (L/2),hA]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hA]
  obtain ⟨R,hR,HR⟩ := radius_secondU_weighted B (c^2) hB (sq_nonneg c) hc1
  let C := A^2+R
  have hCR : R ≤ C := by dsimp [C]; linarith only [sq_nonneg A]
  have hCA : A^2 ≤ C := by dsimp [C]; linarith only [hR]
  refine ⟨min U P,⟨lt_min hU hP,(min_le_left _ _).trans hU1⟩,C,by dsimp [C]; positivity,?_⟩
  intro uIn hu hcut O r f hs hd D p hp
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,H1,H2,_,_,_⟩ :=
    H c K uIn hparam hu (hcut.trans (min_le_left _ _)) O r f hs2 hd
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK hu (hcut.trans (min_le_right _ _))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK hu hP1
  have hdiag (t : ℝ) (ht : (t,t) ∈ D) :
      UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t := by
    obtain ⟨a,b,hab,htT,hTD⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK hu hP1 (t,t) ht
    apply (uniqueDiffOn_Icc hab t ⟨htT.1,htT.2.2⟩).mono
    intro s hm
    exact hTD ⟨hm.1,le_rfl,hm.2⟩
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hpv := (hsub hp).2
  have hpu := hp.2.1
  have hU0 := abs_pos.mpr hpu.ne
  have hV0 := abs_pos.mpr hpv.ne
  let l := fun q => Real.log (O q)
  let x := (|p.1|/|p.2|)^(c^2)
  have hx : 0 < x := by dsimp [x]; positivity
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hOL,_,_,_⟩ := H0 p hp
  have hOU := (H1 p hp).2.2.2.2.2.2.2.2.2.2.1
  have hO := hs.2.2.2.2.2.1 p hp
  have hL1 : |partialU D l p| ≤ A^2/|p.1| := by
    rw [GT03.partialU_log (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp)
      hO.ne',← div_eq_inv_mul,abs_div,abs_of_pos hO]
    have hden : 0 < A⁻¹*x := mul_pos (inv_pos.mpr hA) hx
    calc
      _ ≤ (A*x/|p.1|)/O p := div_le_div_of_nonneg_right hOU hO.le
      _ ≤ (A*x/|p.1|)/(A⁻¹*x) := by gcongr
      _ = _ := by field_simp
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hcenter := hseg p.1 ⟨le_rfl,hp.2.2.1⟩
  have hZR := HR hs hcl hBL hp.2.2.1 hpv hseg
    (radius_secondU_centre hs2 hd hdiag hcl hcenter) (H2.1 p hp).1.2.2.2.2.1 (by
    intro t ht
    let q := (p.1,t)
    have hq := hseg t ht
    have htv := ht.2.trans_lt hpv
    have hr0 := (hd.1 q hq).1
    have hgeom := (H2.1 q hq).1
    have hrU : r q ≤ -p.1 := by
      have hh := hgeom.2.2.2.2.2.1
      dsimp [q] at hh
      linarith only [hh,hpu,htv]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hOH,_,_⟩ := H0 q hq
    have hOU := (H1 q hq).2.2.2.2.2.2.2.2.2.2.1
    dsimp [q] at hOH hOU
    rw [abs_of_neg hpu,abs_of_neg htv] at hOH hOU
    have hO := hs.2.2.2.2.2.1 q hq
    have hqU := neg_pos.mpr hpu
    have hqV := neg_pos.mpr htv
    have hqW := Real.rpow_nonneg (div_nonneg hqU.le hqV.le) (c^2)
    refine ⟨hr0,hrU,?_,?_,?_⟩
    · rw [abs_of_pos hO]
      exact hOH.trans (mul_le_mul_of_nonneg_right hBA hqW)
    · exact hOU.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBA hqW) hqU.le)
    · rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
      exact hgeom.2.2.2.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1))
  have hZR' : |partialU D (partialU D r) p| ≤ R*min (r p*|p.1/p.2|^(c^2)) |p.1| := by
    rw [abs_div,abs_of_neg hpu,abs_of_neg hpv]
    simpa only [Prod.mk.eta] using hZR
  exact ⟨hL1.trans (div_le_div_of_nonneg_right hCA hU0.le),hZR'.trans
    (mul_le_mul_of_nonneg_right hCR
      (le_min (mul_nonneg (hd.1 p hp).1 (by positivity)) hU0.le))⟩

/-- RIE-HU U1–U2 with one cutoff and coefficient for the
enlarged background and both signs of c. -/
theorem background_lapseFirst_radiusSecond_campaign {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda
        (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn) O r phi →
      HasCenterData (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn)
        (phiCenterLog c) O r phi →
      let D := regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn
      ∀ p ∈ D,
      |partialU D (fun q => Real.log (O q)) p| ≤ C/|p.1| ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*|p.1/p.2|^(c^2)) |p.1| := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hn4]) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = q := Real.sq_sqrt hq.le
  have hparam (d : ℝ) (hd : d^2 = q) :
      (d^2,(4 : ℝ)^(zC d-1)*|Lambda|^(1/d^2)) ∈ campaignParameters n Lambda := by
    have hdeq : d^2 = 1-1/(2*(n : ℝ)) := by rw [hd]; dsimp [q]; field_simp [hn0.ne']
    have hdl : (3/4 : ℝ) ≤ d^2 := by
      rw [hd]
      apply (le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      nlinarith only [hn4]
    have hdpos : 0 < d^2 := by linarith only [hdl]
    refine ⟨(d^2,zC d-1),⟨⟨hdl,hdeq.le⟩,?_,?_⟩,rfl⟩
    · unfold zC
      have hi : 1/(2*d^2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hdl])
      linarith only [hi]
    · unfold zC
      have hi : 0 ≤ 1/(2*d^2) := by positivity
      linarith only [hi]
  obtain ⟨Up,hUp,Cp,hCp,Hp⟩ := background_lapseFirst_radiusSecond_registered hn hLambda (hparam c0 hc0)
  obtain ⟨Um,hUm,Cm,hCm,Hm⟩ := background_lapseFirst_radiusSecond_registered hn hLambda
    (hparam (-c0) (by simpa only [neg_sq] using hc0))
  let U0 := min Up Um
  let C := max Cp Cm
  refine ⟨U0,⟨lt_min hUp.1 hUm.1,(min_le_left _ _).trans hUp.2⟩,
    C,hCp.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn hcut O r phi hs hd D p hp
  have hcase : c = c0 ∨ c = -c0 := by
    change c^2 = q at hc
    have hh : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0]
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  rcases hcase with hh | hh
  · subst c
    have H := Hp uIn huIn (hcut.trans (min_le_left _ _)) O r phi hs hd p hp
    exact ⟨H.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      H.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (le_min (mul_nonneg (hd.1 p hp).1 (by positivity)) (abs_nonneg _)))⟩
  · subst c
    have H := Hm uIn huIn (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
    exact ⟨H.1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg _)),
      H.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (le_min (mul_nonneg (hd.1 p hp).1 (by positivity)) (abs_nonneg _)))⟩

end CriticalCollapse.RiEps
