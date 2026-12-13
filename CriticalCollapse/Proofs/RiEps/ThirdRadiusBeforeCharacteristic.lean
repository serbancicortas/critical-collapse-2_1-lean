module

public import CriticalCollapse.Proofs.RiEps.EpsilonBeforeCharacteristic
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven
public import CriticalCollapse.Proofs.C3Fwd.NormalJetLimits

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211 Riabc272 NCData GarfExact Rij276

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): below the prescribed
characteristic, the shifted centre solution gives the sharp third
outgoing radius weight. The coefficient is uniform on the original
intrinsic epsilon range. -/
theorem rieBC3_thirdRadius_beforeCEps {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let a := Elem.uEps eps
      let d := cEps c eps
      let D := regionIEps uIn a c L eps
      ∀ {OE rE phiE : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 L D OE rE phiE →
        HasCenterData D (phiCenterLog d) OE rE phiE →
        ∀ p ∈ D, p.1 < p.2 → p.2 ≤ a →
          |partialV D (partialV D (partialV D rE)) p| ≤ C/|p.2|^2 := by
  obtain ⟨UT,hUT,_,_,HT⟩ := rieBC3_intrinsic_beforeCEps hn hL
  obtain ⟨_,_,B,hB,UB,hUB,_,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨G,hG,HG⟩ := epsilonRegion_uniform_productScales hn hL
  let U := min UT UB
  refine ⟨U,⟨lt_min hUT.1 hUB,(min_le_left _ _).trans hUT.2⟩,B*G,mul_pos hB hG,?_⟩
  intro c hc uIn hu eps he a d D OE rE phiE hsE hdE p hp hstrict hbefore
  have huT : uIn ∈ Ico (-UT) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huB : |uIn| ≤ UB := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,show U ≤ UB from min_le_right _ _]
  obtain ⟨O,r,phi,hs,hd,H⟩ := HT c hc uIn huT eps he
  obtain ⟨_,hEq,_,_,_⟩ := H hsE hdE p hp hstrict hbefore
  let K := curveCoeffEps c L eps
  let E := regionK (d^2) K uIn
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hL hc he.1.le he.2
  have hbox := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hpar
  have hd20 : 0 < d^2 := by linarith only [hbox.1]
  have hd0 : d ≠ 0 := sq_pos_iff.mp hd20
  have ha : a < 0 := Elem.uEps_neg he.1
  have hpE : p ∈ E := Ria279.r63b3srcClipped_epsRegion8 hd0 ha hp
  have hv := (regionK_subset_D0 hbox.2.2 hpE).2
  have hV := abs_pos.mpr hv.ne
  have hUp := abs_pos.mpr hpE.2.1.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hpE.2.1,abs_of_neg hv]
    exact neg_le_neg hpE.2.2.1
  have hhu : -1 ≤ uIn := by linarith only [hu.1,show U ≤ 1 from (min_le_left _ _).trans hUT.2]
  have hGain := (HG c hc uIn hhu eps he p hp 0 le_rfl (abs_nonneg _)).1
  have hdLe : d^2 ≤ c^2 := by
    change ((1-eps)*c)^2 ≤ c^2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [he.1,he.2]) (sq_nonneg c)).trans_eq (one_mul _)
  have hShift : |p.1|^2*|p.1/p.2|^(d^2) ≤ G :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hdLe) (sq_nonneg _)).trans hGain
  obtain ⟨_,_,_,H3,_,_⟩ := HB d K uIn hpar hu.2 huB O r phi (hs 2 le_rfl) hd
  have e3 : ((partialV D)^[3]) rE p = ((partialV E)^[3]) r p := by
    have hE3 := (hs 3 (by decide))
    rw [C3Fwd.p53gConv_normal_eq_frechet_jet hsE.2.1 3 (hsE.2.2.2.1.of_le (by norm_num)) hp,
      C3Fwd.p53gConv_normal_eq_frechet_jet hE3.2.1 3 (hE3.2.2.2.1.of_le (by norm_num)) hpE,
      hEq 3 (by decide)]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at e3
  have hB3 := (H3 p hpE).2.2.2.2.2.2.1
  change _ ≤ B*|p.1|^(d^2+2)*|p.2|^(-d^2-2) at hB3
  have hfactor : |p.1|^(d^2+2)*|p.2|^(-d^2-2) =
      |p.1|^2*|p.1/p.2|^(d^2)/|p.2|^2 := by
    rw [abs_div,Real.div_rpow hUp.le hV.le,
      Real.rpow_add hUp,Real.rpow_two,show -d^2-2 = -(d^2+2) by ring,
      Real.rpow_neg hV.le,Real.rpow_add hV,Real.rpow_two]
    ring
  rw [e3]
  calc
    _ ≤ B*|p.1|^(d^2+2)*|p.2|^(-d^2-2) := hB3
    _ = B*(|p.1|^2*|p.1/p.2|^(d^2)/|p.2|^2) := by rw [← hfactor]; ring
    _ ≤ B*(G/|p.2|^2) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
