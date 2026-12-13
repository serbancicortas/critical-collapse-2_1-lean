module

public import CriticalCollapse.Proofs.RiEps.GammaRemainder
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2–4.3): specialize the uniform
analytic conversion to the landed Garfinkle gamma. Only background log
comparison, background log derivative, and the source remainder and its
v derivative are used as estimate inputs. The constant precedes c, every
field/domain/point, epsilon and theta. This is an auxiliary theorem: its
premises are not asserted to be the full graph predecessor conclusions. -/
theorem gammaDifference_zero_one_of_garfinkleRemainder
    (B L : ℝ) (hB : 0 < B) :
    ∃ C > 0, ∀ {c : ℝ}, c^2 ≤ 1 →
      ∀ {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      p ∈ GarfExact.D0 → UniqueDiffWithinAt ℝ D p →
      DifferentiableWithinAt ℝ g D p → DifferentiableWithinAt ℝ ge D p →
      0 < g p → 0 < ge p →
      ∀ {a theta eps : ℝ}, |p.1| ≤ 1 → 0 ≤ a →
      0 < theta → 4*theta ≤ 1 → 0 ≤ eps → eps ≤ 1 →
      |Real.log (g p) - Real.log (GarfExact.gamma c p)| ≤ B →
      |partialV D (fun q => Real.log (g q)) p| ≤ B/|p.2| →
      |Real.log (ge p) - (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g p))| ≤
        B*eps*|p.1|^a →
      |partialV D (fun q => Real.log (ge q) -
        (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p| ≤ B*eps/|p.2| →
      eps*Real.log |p.1/p.2| ≤ L →
      |ge p-g p| ≤ C*theta⁻¹*eps*|p.1/p.2|^(c^2+4*theta) ∧
      |partialV D (fun q => ge q-g q) p| ≤
        C*theta⁻¹*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  let A := B + 2*Real.log 4 + 1 + 2*Real.exp B + 2*Real.exp B*B + 1
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hBA : B ≤ A := by
    dsimp [A]
    nlinarith [Real.exp_pos B, mul_nonneg (Real.exp_pos B).le hB.le]
  have hLA : B+2*Real.log 4+1 ≤ A := by
    dsimp [A]
    nlinarith [Real.exp_pos B, mul_nonneg (Real.exp_pos B).le hB.le]
  have hGA : 2*Real.exp B ≤ A := by
    dsimp [A]
    nlinarith [Real.exp_pos B, mul_nonneg (Real.exp_pos B).le hB.le]
  have hGvA : 2*Real.exp B*B ≤ A := by
    dsimp [A]
    nlinarith [Real.exp_pos B, mul_nonneg (Real.exp_pos B).le hB.le]
  obtain ⟨C, hC, H⟩ := gammaDifference_zero_one_uniform A L hA
  refine ⟨C, hC, ?_⟩
  intro c hc D g ge p hp hD dg de hg he a theta eps hU1 ha ht ht1 he0 he1
    hcomp hlogv hrem hremv hcap
  have hu : p.1 < 0 := lt_of_le_of_lt hp.1 hp.2
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hp.2.ne
  have hX : 1 ≤ GarfEight.scaleRatio p := by
    unfold GarfEight.scaleRatio
    rw [abs_of_neg hu, abs_of_neg hp.2]
    exact (one_le_div (neg_pos.mpr hp.2)).2 (neg_le_neg hp.1)
  have hG : 0 < GarfExact.gamma c p := by
    unfold GarfExact.gamma GarfExact.lapse
    positivity
  have hsize := GarfEight.garfEight_gammaSize c hp
  have hbg := gammaLogSize_of_garfinkleComparison hg hG hX (sq_nonneg c) hc
    hcomp hsize.1 hsize.2
  have hgamma : |g p| ≤ A*(GarfEight.scaleRatio p)^(c^2) := by
    rw [abs_of_pos hg]
    exact hbg.2.trans (mul_le_mul_of_nonneg_right hGA (by positivity))
  have hlog : |Real.log (g p/2)| ≤ A*(1+Real.log (GarfEight.scaleRatio p)) :=
    hbg.1.trans (mul_le_mul_of_nonneg_right hLA (by
      have := Real.log_nonneg hX
      positivity))
  have hgv : partialV D g p = g p * partialV D (fun q => Real.log (g q)) p := by
    rw [GT03.partialV_log hD dg hg.ne']
    field_simp
  have hgammav : |partialV D g p| ≤ A*(GarfEight.scaleRatio p)^(c^2)/|p.2| := by
    rw [hgv, abs_mul, abs_of_pos hg]
    calc
      _ ≤ (2*Real.exp B*(GarfEight.scaleRatio p)^(c^2))*(B/|p.2|) :=
        mul_le_mul hbg.2 hlogv (abs_nonneg _) (by positivity)
      _ = (2*Real.exp B*B)*(GarfEight.scaleRatio p)^(c^2)/|p.2| := by ring
      _ ≤ _ := by gcongr
  have hlogvA : |partialV D (fun q => Real.log (g q)) p| ≤ A/|p.2| :=
    hlogv.trans (div_le_div_of_nonneg_right hBA hV.le)
  have hremA : |Real.log (ge p) -
      (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g p))| ≤ A*eps*|p.1|^a :=
    hrem.trans (by gcongr)
  have hremvA : |partialV D (fun q => Real.log (ge q) -
      (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p| ≤ A*eps/|p.2| :=
    hremv.trans (by gcongr)
  have hcap' : eps*Real.log (GarfEight.scaleRatio p) ≤ L := by
    simpa only [GarfEight.scaleRatio, abs_div] using hcap
  have result := H hD dg de hg he hX hV hU hU1 ha ht ht1 he0 he1
    hgamma hgammav hlog hlogvA hremA hremvA hcap'
  simpa only [GarfEight.scaleRatio, abs_div] using result

end CriticalCollapse.RiEps
