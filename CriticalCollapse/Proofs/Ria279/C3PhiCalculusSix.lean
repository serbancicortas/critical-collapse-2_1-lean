module

public import CriticalCollapse.Proofs.Ria279.C3PhiHSecondFive
public import CriticalCollapse.Proofs.Ria279.F2Products

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 calculus (RI-GAPS-B L260–264):
the second product rule from local C2 regularity within the original domain. -/
theorem ribC3phi_secondProduct_local6 {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) (hg : ContDiffWithinAt ℝ 2 g D p) :
    partialV D (partialV D (fun q => f q*g q)) p =
      partialV D (partialV D f) p*g p+2*partialV D f p*partialV D g p+
        f p*partialV D (partialV D g) p := by
  have df := hf.differentiableWithinAt (by norm_num)
  have dg := hg.differentiableWithinAt (by norm_num)
  have dfv : DifferentiableWithinAt ℝ (partialV D f) D p :=
    (hf.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt (by norm_num)
  have dgv : DifferentiableWithinAt ℝ (partialV D g) D p :=
    (hg.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt (by norm_num)
  have hef : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 2 f D q := by
    simpa only [insert_eq_of_mem hp] using hf.eventually (by norm_num)
  have heg : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 2 g D q := by
    simpa only [insert_eq_of_mem hp] using hg.eventually (by norm_num)
  have he : partialV D (fun q => f q*g q) =ᶠ[𝓝[D] p]
      (fun q => partialV D f q*g q+f q*partialV D g q) := by
    filter_upwards [self_mem_nhdsWithin,hef,heg] with q hq hqf hqg
    exact partialV_mul (hD q hq) (hqf.differentiableWithinAt (by norm_num))
      (hqg.differentiableWithinAt (by norm_num))
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (fun q => f q*g q)) p =
    partialV D (fun q => partialV D f q*g q+f q*partialV D g q) p at ee
  have ea := partialV_add (hD p hp) (dfv.mul dg) (df.mul dgv)
  have e1 := partialV_mul (hD p hp) dfv dg
  have e2 := partialV_mul (hD p hp) df dgv
  simp only [Pi.mul_def] at ea e1 e2
  rw [ee,ea,e1,e2]
  ring

/-- Graph node RIB-C3PHI, P-G2 calculus (RI-GAPS-B L260–264):
local C2 second derivative of a sum, within D. -/
theorem ribC3phi_secondAdd_local6 {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) (hg : ContDiffWithinAt ℝ 2 g D p) :
    partialV D (partialV D (fun q => f q+g q)) p =
      partialV D (partialV D f) p+partialV D (partialV D g) p := by
  have hef : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 2 f D q := by
    simpa only [insert_eq_of_mem hp] using hf.eventually (by norm_num)
  have heg : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 2 g D q := by
    simpa only [insert_eq_of_mem hp] using hg.eventually (by norm_num)
  have he : partialV D (fun q => f q+g q) =ᶠ[𝓝[D] p]
      (fun q => partialV D f q+partialV D g q) := by
    filter_upwards [self_mem_nhdsWithin,hef,heg] with q hq hqf hqg
    exact partialV_add (hD q hq) (hqf.differentiableWithinAt (by norm_num))
      (hqg.differentiableWithinAt (by norm_num))
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  exact ee.trans (partialV_add (hD p hp)
    ((hf.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt (by norm_num))
    ((hg.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt (by norm_num)))

/-- Graph node RIB-C3PHI, P-G2 calculus (RI-GAPS-B L261–264):
local C2 second derivative of a constant multiple. -/
theorem ribC3phi_secondConst_local6 {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (a : ℝ) (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) :
    partialV D (partialV D (fun q => a*f q)) p = a*partialV D (partialV D f) p := by
  have ee := ribC3phi_secondProduct_local6 (f := fun _ => a) hD hp contDiffWithinAt_const hf
  have ec (b : ℝ) : partialV D (fun _ => b) = (fun _ => 0) := by
    funext q
    simp [partialV]
  simpa only [ec,zero_mul,mul_zero,zero_add] using ee

end CriticalCollapse.Ria279
