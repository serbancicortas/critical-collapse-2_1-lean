module

public import CriticalCollapse.Proofs.RrChainE.Sharpness
public import CriticalCollapse.Proofs.RrChainE.WeakExport
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Elem NCData Rrx294
open scoped Topology

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3): every fixed
polynomial sharpness scale lies strictly above the exponential corner
cutoff, uniformly in the initial cone. -/
theorem rrF1FA_cutoffBelowScale {q delta : ℝ} (hq : 0 < q) (hd : 0 < delta) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, |uEps eps|^q < delta*eps := by
  filter_upwards [rrP_cutoffPower_sq hq,Ioo_mem_nhdsGT hd] with eps hcut he
  exact hcut.trans_lt (by nlinarith only [he.1,he.2])

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3): the literal source
point U=min(|u_in|,(delta epsilon)^(1/(c²+1))) is admissible on the first
strip whenever the polynomial scale is above the corner cutoff. Its
power is at most delta epsilon, as required by the ratio lower bound.
No strip estimate or lower bound for an actual field is assumed here. -/
theorem rrF1FA_sourcePoint {c Λ uIn eps delta : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (huIn : uIn < 0) (huIn1 : -1 < uIn)
    (he : 0 < eps) (he1 : eps < eps1 uIn) (hd : 0 < delta)
    (hscale : |uEps eps|^(c^2+1) < delta*eps) :
    let U := min |uIn| ((delta*eps)^((c^2+1)⁻¹))
    0 < U ∧ uIn ≤ -U ∧ -U < uEps eps ∧ U^(c^2+1) ≤ delta*eps ∧
      (-U,vCurveEps c Λ eps (uEps eps)) ∈ firstStrip uIn c Λ eps := by
  let U := min |uIn| ((delta*eps)^((c^2+1)⁻¹))
  have hq : 0 < c^2+1 := by positivity
  have hroot : 0 < (delta*eps)^((c^2+1)⁻¹) := Real.rpow_pos_of_pos (mul_pos hd he) _
  have hU : 0 < U := lt_min (abs_pos.mpr huIn.ne) hroot
  have hrootPow : ((delta*eps)^((c^2+1)⁻¹))^(c^2+1) = delta*eps :=
    Real.rpow_inv_rpow (mul_pos hd he).le hq.ne'
  have hTroot : |uEps eps| < (delta*eps)^((c^2+1)⁻¹) := by
    apply (Real.rpow_lt_rpow_iff (abs_nonneg _) hroot.le hq).mp
    rwa [hrootPow]
  have hbetween := (bn01_between_iff huIn huIn1 he).mpr he1
  have hTIn : |uEps eps| < |uIn| := by
    rw [abs_of_neg hbetween.2,abs_of_neg huIn]
    exact neg_lt_neg hbetween.1
  have hTU : |uEps eps| < U := lt_min hTIn hTroot
  have hu0 : uIn ≤ -U := by
    have hh : U ≤ |uIn| := min_le_left _ _
    rw [abs_of_neg huIn] at hh
    linarith only [hh]
  have huEnd : -U < uEps eps := by
    rw [abs_of_neg hbetween.2] at hTU
    linarith only [hTU]
  have hpow : U^(c^2+1) ≤ delta*eps := by
    rw [← hrootPow]
    exact Real.rpow_le_rpow hU.le (min_le_right _ _) hq.le
  have hm := (RrChainC.rr64bW_curveStrictMono hΛ hc).monotoneOn
    (show -U ∈ Iic (0 : ℝ) by exact (neg_neg_of_pos hU).le)
    hbetween.2.le huEnd.le
  have hv := vCurveEps_neg c Λ eps (uEps eps) hΛ hc hbetween.2
  exact ⟨hU,hu0,huEnd,hpow,⟨⟨hu0,huEnd.le,hm,hv.le⟩,by simp only [mem_ofPred_eq,le_refl]⟩⟩

end CriticalCollapse.RrChainE
