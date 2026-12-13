module

public import CriticalCollapse.Proofs.RiEps.BackgroundSecondURegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1, background inputs):
the total scalar mixed second jet follows from landed RR-63A-U and
the explicit Garfinkle bound, including the centre. No assumed
numerical jet is added. The coefficient precedes the cone and fields;
its parameters here are n,Lambda,c,K in the compact parameter box. -/
theorem background_scalar_mixed_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialV D phi) p| ≤ C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have hh := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [hh]
  obtain ⟨Bg,hBg,Hgeo⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  refine ⟨UB,⟨hUB,hUB1⟩,BB*Bg+1,by positivity,?_⟩
  intro uIn huIn hcut O r phi hs hd D p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  obtain ⟨_H0,_H1,H2,_HBG2,_HBG3,_HBGM⟩ := HB c K uIn hparam huIn hcut O r phi hs2 hd
  clear HB _H0 _H1 _HBG2 _HBG3 _HBGM
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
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
  apply hUV p hp
  rw [abs_of_neg hp.2.1]
  have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hUB1
  linarith only [hh,hp.1]

end CriticalCollapse.RiEps
