module

public import CriticalCollapse.Proofs.RrChainA.TableApplication
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 Ri211 Riabc272 Ria279

/-- Graph node RR-P, source parameter range (P63-65-RERUNS L95–104):
the integer n relation gives exactly the background compact interval. -/
theorem rrP_sourceParameterBounds {n : ℕ} {c : ℝ} (hn : 4 ≤ n)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) : (7/8 : ℝ) ≤ c^2 ∧ c^2 < 1 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hceq : c^2 = 1-1/(2*(n : ℝ)) := by rw [hc]; field_simp
  have hrec : 1/(2*(n : ℝ)) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hnR]
  rw [hceq]
  constructor
  · linarith only [hrec]
  · have hh : 0 < 1/(2*(n : ℝ)) := by positivity
    linarith only [hh]

/-- Graph node R63B-2, radius reading (RR-63B-STEPS L120–126):
the source bootstrap comparison gap<=4r_epsilon costs exactly 4^5 for
all Table T2 finite sums. The corrected coefficient becomes 2^60. -/
theorem r63b2_actualRadiusWeight (s : Finset (Fin 13))
    {c eps gap rE U V C Q : ℝ} (hgap : 0 ≤ gap) (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hRE : gap/4 ≤ rE)
    (hQ : |Q| ≤ (2 : ℝ)^(50 : ℕ)*C*∑ i ∈ s,
      gap^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*
        V^(tableT2V ((cEps c eps)^2) i)) :
    |Q| ≤ (2 : ℝ)^(60 : ℕ)*C*∑ i ∈ s,
      rE^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*
        V^(tableT2V ((cEps c eps)^2) i) := by
  have hrE : 0 ≤ rE := by linarith only [hgap,hRE]
  have hw : (∑ i ∈ s, gap^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*
        V^(tableT2V ((cEps c eps)^2) i)) ≤
      (4 : ℝ)^(5 : ℕ)*(∑ i ∈ s, rE^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*
        V^(tableT2V ((cEps c eps)^2) i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := r63b2_radiusConversion hgap hrE (by linarith only [hRE])
      (r63b2_tableRadius i).1 (r63b2_tableRadius i).2
    have H := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ U^(tableT2U ((cEps c eps)^2) i)*V^(tableT2V ((cEps c eps)^2) i) by positivity)
    nlinarith only [H]
  have H := mul_le_mul_of_nonneg_left hw (show 0 ≤ (2 : ℝ)^(50 : ℕ)*C by positivity)
  calc
    |Q| ≤ _ := hQ
    _ ≤ (2 : ℝ)^(50 : ℕ)*C*((4 : ℝ)^(5 : ℕ)*(∑ i ∈ s,
      rE^(tableT2Radius i)*U^(tableT2U ((cEps c eps)^2) i)*V^(tableT2V ((cEps c eps)^2) i))) := H
    _ = _ := by norm_num; ring

/-- Graph node R63B-2 (RR-63B-STEPS L90–126, K-1/K-2): the full
Table T2 transfer on the actual epsilon region above the seam. The only
quantity-specific inputs are precisely the node's scaling and background
weight bound. Log width, original-background inclusion, parameter changes
and the radius-gap comparison are derived, with the common coefficient 2^50
and no finite-sum-size loss. Cutoffs precede all fields and epsilon. -/
theorem r63b2_actualTable {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, uEps eps < p.2 →
      ∀ (s : Finset (Fin 13)) (C Qbg Qeps coeff : ℝ),
      0 ≤ C → |coeff| ≤ 1 → Qeps = coeff*Qbg →
      |Qbg| ≤ C*∑ i ∈ s, (r (uEps eps,p.2))^(tableT2Radius i)*
        |uEps eps|^(tableT2U (c^2) i)*|p.2|^(tableT2V (c^2) i) →
      |Qeps| ≤ (2 : ℝ)^(50 : ℕ)*C*∑ i ∈ s,
        (p.2-p.1)^(tableT2Radius i)*|p.1|^(tableT2U ((cEps c eps)^2) i)*
          |p.2|^(tableT2V ((cEps c eps)^2) i) ∧
      ∀ rE : ℝ, (p.2-p.1)/4 ≤ rE →
      |Qeps| ≤ (2 : ℝ)^(60 : ℕ)*C*∑ i ∈ s,
        rE^(tableT2Radius i)*|p.1|^(tableT2U ((cEps c eps)^2) i)*
          |p.2|^(tableT2V ((cEps c eps)^2) i) := by
  obtain ⟨C0,hC0,C1,hC1,U,hU,hU1,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨epsW,heW,heW1,HW⟩ := rrP_regionWidths hn hΛ
  let epsB := min epsW (1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
  refine ⟨U,hU,hU1,epsB,lt_min heW (by positivity),
    (min_le_left _ _).trans heW1,?_⟩
  intro c eps uIn hc heps heB huIn huCut Ω r φ hs hd p hp hv s C Qbg Qeps coeff hC hcoeff hscale hQ
  have he1 : eps ≤ 1/16 := (heB.trans (min_le_left _ _)).trans heW1
  have hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) := heB.trans (min_le_right _ _)
  have hUin1 : -1 ≤ uIn := by
    have hh := (neg_le_neg (huCut.trans hU1)).trans (neg_abs_le uIn)
    linarith only [hh]
  have hwidth := HW c eps uIn hc heps (heB.trans (min_le_left _ _)) hUin1 p hp
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c (curveCoeffEps c Λ 0) uIn hparam huIn huCut Ω r φ hs hd
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hmem := rrP_boundaryInclusion hΛ hc0 hc1 heps he1 hecut hp hv.le
  have hgeom := (H.2.2.1.1 (uEps eps,p.2) hmem).1
  have hr0 : 0 ≤ r (uEps eps,p.2) := (hd.1 _ hmem).1
  have hrr : r (uEps eps,p.2) ≤ p.2-p.1 := by
    have hupper := hgeom.2.2.2.2.2.1
    dsimp only at hupper
    linarith only [hupper,hp.2.1,hv]
  have hmain := r63b2_tableApplication s hc0 hc1 heps he1 hr0 hrr
    (abs_nonneg _) hwidth.2.2.1 (abs_pos.mpr hwidth.1.ne)
    (abs_pos.mpr hwidth.2.1.ne) hwidth.2.2.1 hwidth.2.2.2.2.1
    hwidth.2.2.2.2.2.2.1 hC hcoeff hscale hQ
  refine ⟨hmain,?_⟩
  intro rE hRE
  exact r63b2_actualRadiusWeight s (sub_nonneg.mpr hp.2.2.1) (abs_nonneg _) (abs_nonneg _) hC hRE hmain

end CriticalCollapse.RrChainA
