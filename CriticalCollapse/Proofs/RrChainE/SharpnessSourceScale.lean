module

public import CriticalCollapse.Proofs.RrChainE.SharpnessRemainders
public import CriticalCollapse.Proofs.RrChainE.SharpnessCornerWeights
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Elem NCData Rrx294 RrChainA RrChainC
open scoped Topology

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3 and review R1–R3): at the actual
minimum-scale test point, the three terminal outgoing weights are all
absorbed by the corresponding epsilon-squared remainders. At fixed
initial cone and fixed delta, the test point is strictly between the
two incoming endpoints for all sufficiently small positive epsilon.
Its outgoing coordinate here is the terminal edge of the closed strip. -/
theorem rrF1FA_sourceCornerAtScale {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B ≥ (1 : ℝ), ∀ c uIn delta : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → -1 < uIn → uIn < 0 → 0 < delta →
      ∀ᶠ eps : ℝ in 𝓝[>] 0, eps < eps1 uIn →
        let U := min |uIn| ((delta*eps)^((c^2+1)⁻¹))
        let m := firstStripIndex c eps
        let V := firstStripPowerV c eps (epsilonSeam c Λ eps)
        let T := |uEps eps|
        0 < U ∧ uIn < -U ∧ -U < uEps eps ∧ U^(c^2+1) ≤ delta*eps ∧
        (-U,epsilonSeam c Λ eps) ∈ RrChainC.firstStrip c Λ uIn eps ∧
        |V|^(m-1)*T^(-(1/2 : ℝ)) ≤ B*eps^2 ∧
        |V|^(m-1)*T^(-(1/2 : ℝ)) ≤ B*eps^2*U^(c^2+3/2) ∧
        |V|^(2*m-2) ≤ B*eps^2*U^(c^2+2) ∧
        |V|^(m-2) ≤ B*eps^2*U^(c^2+3/2) ∧
        T^(c^2+3/2) ≤ U^(c^2+3/2)/2 := by
  obtain ⟨B,hB,HB⟩ := rrF1FA_cornerWeights hn hΛ
  refine ⟨B,hB,?_⟩
  intro c uIn delta hc hu1 hu hd
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 < 1/(200*(n : ℝ)^2) := by positivity
  have hq : 0 < c^2+1 := by positivity
  have hCone : 0 < |uIn|^(c^2+1)/delta :=
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _) hd
  have hRadius := rrF1FA_cornerRemainder hu hd hq (b := 1/2) (by norm_num)
    (h := c^2+2) (by positivity)
  have hScalar := rrF1FA_cornerRemainder hu hd hq (b := 1/2) (by norm_num)
    (h := c^2+3/2) (by positivity)
  have hCutoff := rrF1FA_cornerRemainder hu hd hq (b := c^2+3/2) (by positivity)
    (h := c^2+3/2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hE,Ioo_mem_nhdsGT hCone,
    rrF1FA_cutoffBelowScale hq hd,rrP_cutoffPower_sq (b := 1/2) (by norm_num),
    hRadius,hScalar,hCutoff] with eps he heC hsmall hLapseCut hRadiusCut hScalarCut hTerminal
  intro heSource U m V T
  have hhe : eps ≤ 1/(200*(n : ℝ)^2) := he.2.le
  have he3200 : eps ≤ 1/3200 := hhe.trans
    (one_div_le_one_div_of_le (by norm_num)
      (by nlinarith))
  have he16 : eps ≤ 1/16 := he3200.trans (by norm_num)
  have hpar := rrP_sourceParameterBounds hn hc
  have hs := rrP_parameterShifts hpar.1 hpar.2 he.1.le he16
  have hcE : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hs.2.2.2.1])
  obtain ⟨hU,_,hend,hscale,hmem⟩ :=
    rrF1FA_sourcePoint hΛ hcE hu hu1 he.1 heSource hd hsmall
  have hroot : (delta*eps)^((c^2+1)⁻¹) < |uIn| := by
    have hscaled := (lt_div_iff₀ hd).mp heC.2
    apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (mul_nonneg hd.le he.1.le) _)
      (abs_nonneg _) hq).mp
    rw [Real.rpow_inv_rpow (mul_nonneg hd.le he.1.le) hq.ne']
    rwa [mul_comm]
  have hUin : uIn < -U := by
    have hLess : U < |uIn| := (min_le_right |uIn| ((delta*eps)^((c^2+1)⁻¹))).trans_lt hroot
    rw [abs_of_neg hu] at hLess
    linarith only [hLess]
  obtain ⟨hL,hR,hS⟩ := HB c eps hc he.1 hhe
  have hmem' : (-U,epsilonSeam c Λ eps) ∈ RrChainC.firstStrip c Λ uIn eps := hmem
  refine ⟨hU,hUin,hend,hscale,hmem',?_,?_,?_,?_,?_⟩
  · exact hL.trans (mul_le_mul_of_nonneg_left hLapseCut (by linarith))
  · have H : T^(1/2 : ℝ) ≤ eps^2*U^(c^2+3/2) := by simpa only [one_div] using hScalarCut
    exact hL.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (by linarith))
  · have H : T^(1/2 : ℝ) ≤ eps^2*U^(c^2+2) := by simpa only [one_div] using hRadiusCut
    exact hR.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (by linarith))
  · have H : T^(1/2 : ℝ) ≤ eps^2*U^(c^2+3/2) := by simpa only [one_div] using hScalarCut
    exact hS.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (by linarith))
  · have H : T^(c^2+3/2) ≤ eps^2*U^(c^2+3/2) := by simpa only [one_div] using hTerminal
    have he2 : eps^2 ≤ 1/2 := by nlinarith only [he.1,he16,mul_nonneg he.1.le (sub_nonneg.mpr he16)]
    calc
      _ ≤ eps^2*U^(c^2+3/2) := H
      _ ≤ (1/2)*U^(c^2+3/2) := mul_le_mul_of_nonneg_right he2 (Real.rpow_nonneg hU.le _)
      _ = _ := by ring

end CriticalCollapse.RrChainE
