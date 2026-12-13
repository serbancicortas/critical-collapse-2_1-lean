module

public import CriticalCollapse.Proofs.RiEps.ScalarWeightedAudited
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.BackgroundHigherU
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.Riasm275.MetricRegion

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph nodes RIE-DU/RIE-HU (RIEOPEN-CLOSE §§3.3,4.1): the
second-u background scalar row and its radius-weighted mixed third row
follow from landed Region I estimates and finite-C3 scalar transport.
Only the primitive solution and centre datum are hypotheses. The
coefficient is fixed before the cone and fields; its explicit parameter
scope here is n,Lambda,c,K, with (c²,K) in the compact parameter box.
This component does not assert the unweighted mixed-third D-MISS row. -/
theorem background_secondU_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialU D phi) p| ≤ C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) ∧
      r p*|partialU D (partialU D (partialV D phi)) p| ≤
        C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
  have hparams := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  obtain ⟨hc,hc1,hK⟩ := hparams
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have hh := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [hh]
  obtain ⟨Bg,hBg,Hgeo⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min UB BT
  have hU0 : 0 < U0 := lt_min hUB hBT
  have hU01 : U0 ≤ 1 := (min_le_left _ _).trans hUB1
  let B := 2+BB+Bg+BB*Bg+|Lambda/2| *BB
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBBb : BB ≤ B := by dsimp only [B]; nlinarith only [hBg,hBB,mul_nonneg hBB.le hBg.le,mul_nonneg (abs_nonneg (Lambda/2)) hBB.le]
  have hBgb : 1+Bg ≤ B := by dsimp only [B]; nlinarith only [hBB,mul_nonneg hBB.le hBg.le,mul_nonneg (abs_nonneg (Lambda/2)) hBB.le]
  have hBmix : BB*Bg+1 ≤ B := by dsimp only [B]; nlinarith only [hBB,hBg,mul_nonneg (abs_nonneg (Lambda/2)) hBB.le]
  have hBL : |Lambda/2| *BB ≤ B := by dsimp only [B]; nlinarith only [hBB,hBg,mul_nonneg hBB.le hBg.le]
  have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith only [hBB,hBg,mul_nonneg hBB.le hBg.le,mul_nonneg (abs_nonneg (Lambda/2)) hBB.le]
  obtain ⟨C,hC,H⟩ := scalarWave_secondU_weighted_audited B hB
  refine ⟨U0,⟨hU0,hU01⟩,C,hC,?_⟩
  intro uIn huIn hcut O r phi hs hd D p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hcutB : |uIn| ≤ UB := hcut.trans (min_le_left _ _)
  have hcutT : |uIn| ≤ BT := hcut.trans (min_le_right _ _)
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn hcutT
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  obtain ⟨H0,H1,H2,_HBG2,_HBG3,_HBGM⟩ := HB c K uIn hparam huIn hcutB O r phi hs2 hd
  clear HB _HBG2 _HBG3 _HBGM
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hnegV : p.2 < 0 := (hD0 hp).2
  have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hnegV.ne
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hU01
    linarith only [hh,hp.1]
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    apply (one_le_div hV).2
    rw [abs_of_neg hp.2.1,abs_of_neg hnegV]
    exact neg_le_neg hp.2.2.1
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hr0 : r (p.1,p.1) = 0 := (hd.1 _ (hseg p.1 ⟨le_rfl,hp.2.2.1⟩)).2.mpr rfl
  have hwave (q : ℝ × ℝ) (hq : q ∈ D) :
      2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0 := by
    linear_combination (hs.2.2.2.2.2.2 q hq).1
  have hgc : ContDiffOn ℝ 3 (GarfExact.phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hD0
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,hc1,abs_nonneg c]
  have hUV (q : ℝ × ℝ) (hq : q ∈ D) (hUq : |q.1| ≤ 1) :
      |partialU D (partialV D phi) q| ≤ (BB*Bg+1)/|q.1|^2*|q.1/q.2|^(1/2 : ℝ) := by
    have hqu : 0 < |q.1| := abs_pos.mpr hq.2.1.ne
    have hqv : 0 < |q.2| := abs_pos.mpr (hD0 hq).2.ne
    have hqX : 0 < |q.1/q.2| := by rw [abs_div]; positivity
    have hqgeo := (H2.1 q hq).1
    have hrq : 0 ≤ r q := (hd.1 q hq).1
    have hrU : r q ≤ |q.1| := by
      have hh := hqgeo.2.2.2.2.2.1
      rw [abs_of_neg hq.2.1]
      have hqvn := (hD0 hq).2
      linarith only [hh,hqvn,hq.2.1]
    have hscale := (Hgeo hq hUq hrq hrU).2.2.2.1
    let f := fun q => phi q-GarfExact.phi c q
    have hrem := (H2.1 q hq).2.2.2.2.2.2
    have hw : |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2) =
        |q.1|^(-1 : ℝ)*|q.1/q.2|^(c^2+1/2) := by
      rw [abs_div,Real.div_rpow hqu.le hqv.le,
        div_eq_mul_inv (|q.1|^(c^2+1/2)) (|q.2|^(c^2+1/2)),← Real.rpow_neg hqv.le,
        ← mul_assoc,← Real.rpow_add hqu]
      congr 1 <;> ring
    have hsplit : |q.1/q.2|^(c^2+1/2) = |q.1/q.2|^(c^2)*|q.1/q.2|^(1/2 : ℝ) :=
      Real.rpow_add hqX _ _
    have hrem' : |partialU D (partialV D f) q| ≤
        (BB*Bg)/|q.1|^2*|q.1/q.2|^(1/2 : ℝ) := by
      rw [hw,hsplit] at hrem
      calc
        _ ≤ BB*r q*(|q.1|^(-1 : ℝ)*(|q.1/q.2|^(c^2)*|q.1/q.2|^(1/2 : ℝ))) := hrem
        _ = (BB*(r q*|q.1| *|q.1/q.2|^(c^2)))/|q.1|^2*|q.1/q.2|^(1/2 : ℝ) := by
          rw [Real.rpow_neg_one]
          field_simp [hqu.ne']
        _ ≤ _ := by gcongr
    have hfv : EqOn (partialV D f) (fun q => partialV D phi q-partialV D (GarfExact.phi c) q) D :=
      fun q hq => partialV_sub (hs.2.1 q hq)
        (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq) (hgc.differentiableOn (by norm_num) q hq)
    have hfg : partialU D (partialV D f) q =
        partialU D (partialV D phi) q-partialU D (partialV D (GarfExact.phi c)) q := by
      rw [partialU_congr hfv hq,partialU_sub (hs.2.1 q hq)
        (differentiableWithinAt_partialV (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hq)
        (differentiableWithinAt_partialV (hgc.of_le (by norm_num)) hs.2.1 hq)]
    have eg : EqOn (partialV D (GarfExact.phi c)) (partialV D0 (GarfExact.phi c)) D :=
      fun q hq => Model2.partialV_subset hD0 hs.2.1 hq
        ((garfExact_smooth c).2.differentiableOn (by simp) q (hD0 hq))
    have eg2 : partialU D (partialV D (GarfExact.phi c)) q =
        partialU D0 (partialV D0 (GarfExact.phi c)) q := by
      rw [partialU_congr eg hq]
      exact Model2.partialU_subset hD0 hs.2.1 hq
        ((contDiffOn_partialV (n := 2) ((garfExact_smooth c).2.of_le (by simp)) garfExact_uniqueDiff).differentiableOn (by norm_num) q (hD0 hq))
    have hgar := (GarfEight.garfEight_sourceBounds c hcabs (hD0 hq)).2.2.1
    rw [← (higherU_weight_identities hqu hqv).1,← abs_div,Real.rpow_neg (abs_nonneg q.1),Real.rpow_two] at hgar
    have hgar' : |partialU D (partialV D (GarfExact.phi c)) q| ≤
        1/|q.1|^2*|q.1/q.2|^(1/2 : ℝ) := by rw [eg2]; simpa only [div_eq_mul_inv,one_mul] using hgar
    calc
      _ = |partialU D (partialV D f) q+partialU D (partialV D (GarfExact.phi c)) q| := by rw [hfg]; congr 1; ring
      _ ≤ |partialU D (partialV D f) q|+|partialU D (partialV D (GarfExact.phi c)) q| := abs_add_le _ _
      _ ≤ (BB*Bg)/|q.1|^2*|q.1/q.2|^(1/2 : ℝ)+1/|q.1|^2*|q.1/q.2|^(1/2 : ℝ) := add_le_add hrem' hgar'
      _ = _ := by ring
  apply H hs.2.1 hclosure (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
    hwave hp.2.2.1 hU hX hseg hr0
  intro t ht
  have hq := hseg t ht
  have htneg : t < 0 := ht.2.trans_lt hnegV
  have htV : 0 < |t| := abs_pos.mpr htneg.ne
  have hXt : |p.1/t| ≤ |p.1/p.2| := by
    rw [abs_div,abs_div]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hV
    rw [abs_of_neg htneg,abs_of_neg hnegV]
    exact neg_le_neg ht.2
  have hG := (H2.1 (p.1,t) hq).1
  have hrq : 0 ≤ r (p.1,t) := (hd.1 _ hq).1
  have hrU : r (p.1,t) ≤ |p.1| := by
    have hh := hG.2.2.2.2.2.1
    rw [abs_of_neg hp.2.1]
    linarith only [hh,htneg,hp.2.1]
  have hscale := (Hgeo hq hU1 hrq hrU).2.2.2.1
  obtain ⟨_hf,_hF,_hW,_hWU,_hWV,_hfU,_hfV,_hlV,_hlU,_hOV,_hOU,_hrVV,hrUU,_hrest⟩ := H1 (p.1,t) hq
  have hder := H2.2.1 (p.1,t) hq
  let R := |p.1|+r (p.1,t)*|p.1/t|^(c^2)
  have hRU : R*|p.1| ≤ B := by
    have hsq : |p.1|^2 ≤ 1 := by nlinarith only [hU1,hU]
    have hh : R*|p.1| ≤ 1+Bg := by dsimp only [R]; nlinarith only [hsq,hscale]
    exact hh.trans hBgb
  have hR1 : |p.1| ≤ R := by
    dsimp only [R]
    linarith only [mul_nonneg hrq (Real.rpow_nonneg (abs_nonneg (p.1/t)) (c^2))]
  have hR2 : r (p.1,t)*|p.1/t|^(c^2) ≤ R := by dsimp only [R]; linarith only [hU]
  refine ⟨hG.1,hG.2.1,?_,R,?_,?_,hRU,?_,?_,?_⟩
  · have hh := hG.2.2.1
    rw [abs_of_nonpos (by linarith only [hh] : partialU D r (p.1,t) ≤ 0)]
    exact hG.2.2.2.1.trans (by linarith only [hB1])
  · exact hrUU.trans (by gcongr)
  · have heq := (hs.2.2.2.2.2.2 (p.1,t) hq).2.1
    have hab : |partialU D (partialV D r) (p.1,t)| = |Lambda/2| *O (p.1,t)*r (p.1,t) := by
      have hh : partialU D (partialV D r) (p.1,t) = (Lambda/2)*O (p.1,t)*r (p.1,t) := by linarith only [heq]
      rw [hh,abs_mul,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ hq),abs_of_nonneg hrq]
    rw [hab]
    obtain ⟨_hg0,_hglo,_hghi,_hrd,_hrlo,_hrhi,_hrv,_hrvc,_hru,_hrm,_henergy,_hlog,_hOlo,hO,_hgRest⟩ := H0 (p.1,t) hq
    calc
      _ ≤ |Lambda/2| *(BB*(|p.1|/|t|)^(c^2))*r (p.1,t) := by gcongr
      _ = (|Lambda/2| *BB)*(r (p.1,t)*|p.1/t|^(c^2)) := by rw [abs_div p.1 t]; ring
      _ ≤ _ := by gcongr
  · exact hder.1.trans (by gcongr)
  · have hh := hder.2.1
    have hw : |p.1*t|^(-(1:ℝ)/2) = |p.1|⁻¹*|p.1/t|^(1/2 : ℝ) := by
      rw [abs_mul,abs_div,Real.div_rpow hU.le htV.le,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        div_eq_mul_inv (|p.1|^(1/2 : ℝ)) (|t|^(1/2 : ℝ)),← Real.rpow_neg htV.le,
        ← Real.rpow_neg_one,← mul_assoc,← Real.rpow_add hU]
      norm_num
    rw [hw] at hh
    calc
      _ ≤ BB*(|p.1|⁻¹*|p.1/t|^(1/2 : ℝ)) := hh
      _ = (BB/|p.1|)*|p.1/t|^(1/2 : ℝ) := by ring
      _ ≤ B/|p.1| *|p.1/p.2|^(1/2 : ℝ) := by gcongr
  · exact (hUV (p.1,t) hq hU1).trans (by gcongr)

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1, first D-MISS row):
the registered second-u scalar bound and explicit Garfinkle jets prove
the background remainder bound without an RIE-HU hypothesis. Its
parameter scope is n,Lambda,c,K, as in the preceding component. -/
theorem background_tilde_secondU_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialU D (fun q => phi q-GarfExact.phi c q)) p| ≤
        C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
  obtain ⟨U0,hU0,C,hC,H⟩ := background_secondU_registered hn hLambda hparam
  obtain ⟨_hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,hc1,abs_nonneg c]
  refine ⟨U0,hU0,C+1,by linarith only [hC],?_⟩
  intro uIn huIn hcut O r phi hs hd D p hp
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hG3 : ContDiffOn ℝ 3 (GarfExact.phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hsub
  have hlin := (partialU_highOrder_sub hs.2.1 hs.2.2.2.2.1 hG3 hp).1
  have hgar := (garfinkle_highU_bounds c (hsub hp)).1
  rw [← (higherU_weight_identities (abs_pos.mpr hp.2.1.ne)
    (abs_pos.mpr (hsub hp).2.ne)).1,← abs_div,
    Real.rpow_neg (abs_nonneg p.1),Real.rpow_two] at hgar
  have hgar' : |partialU D (partialU D (GarfExact.phi c)) p| ≤
      1/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
    rw [(garfinkle_highU_restrict hsub hs.2.1 c).1 hp]
    calc
      _ ≤ |c| *((|p.1|^2)⁻¹*|p.1/p.2|^(1/2 : ℝ)) := hgar
      _ ≤ 1*((|p.1|^2)⁻¹*|p.1/p.2|^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcabs (by positivity)
      _ = _ := by ring
  rw [hlin]
  calc
    _ ≤ |partialU D (partialU D phi) p|+|partialU D (partialU D (GarfExact.phi c)) p| := abs_sub _ _
    _ ≤ C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ)+1/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) :=
      add_le_add (H uIn huIn hcut O r phi hs hd p hp).1 hgar'
    _ = _ := by ring

end CriticalCollapse.RiEps
