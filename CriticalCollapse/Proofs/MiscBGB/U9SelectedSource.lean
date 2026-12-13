module

public import CriticalCollapse.Proofs.MiscBGB.U9Root

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Ri211 Riabc272 Ria279 NCData
open scoped ContDiff

/-- RR-63A-CLOSE section 7: the source uniform construction fixes U_*
before selecting parameters, the initial cone, or epsilon. -/
noncomputable def u9SourceCutoff {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) : ℝ :=
  Classical.choose (rr63aU_existence7 hn hLambda)

/-- RR-63A-CLOSE section 7: the selected U_* supplies the entire smooth
centre-data existence and uniqueness package, before any background use. -/
theorem u9SourceCutoff_spec {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    0 < u9SourceCutoff hn hLambda ∧ u9SourceCutoff hn hLambda ≤ 1 ∧
    ∀ c K uIn : ℝ, (c ^ 2, K) ∈ campaignParameters n Lambda →
      uIn < 0 → |uIn| ≤ u9SourceCutoff hn hLambda →
      ∃ O r phi : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda (regionK (c ^ 2) K uIn) O r phi) ∧
        HasCenterData (regionK (c ^ 2) K uIn) (phiCenterLog c) O r phi ∧
        ContDiffOn ℝ ∞ O (regionK (c ^ 2) K uIn) ∧
        ContDiffOn ℝ ∞ r (regionK (c ^ 2) K uIn) ∧
        ContDiffOn ℝ ∞ phi (regionK (c ^ 2) K uIn) ∧
        ∀ O' r' phi' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Lambda (regionK (c ^ 2) K uIn) O' r' phi' →
          HasCenterData (regionK (c ^ 2) K uIn) (phiCenterLog c) O' r' phi' →
          EqOn O O' (regionK (c ^ 2) K uIn) ∧
          EqOn r r' (regionK (c ^ 2) K uIn) ∧
          EqOn phi phi' (regionK (c ^ 2) K uIn) :=
  Classical.choose_spec (rr63aU_existence7 hn hLambda)

variable {n : ℕ} {Lambda c K uIn : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hpar : (c ^ 2, K) ∈ campaignParameters n Lambda)
    (huIn : uIn < 0) (hcut : |uIn| ≤ u9SourceCutoff hn hLambda)

/-- RR-63A-CLOSE section 7(a): the lapse of the selected Prop. 3.1
solution X', in the centre-normalized (u,v) chart. -/
noncomputable def u9SourceLapse : ℝ × ℝ → ℝ :=
  Classical.choose ((u9SourceCutoff_spec hn hLambda).2.2 c K uIn hpar huIn hcut)

/-- RR-63A-CLOSE section 7(a): the radius of the same selected X'. -/
noncomputable def u9SourceRadius : ℝ × ℝ → ℝ :=
  Classical.choose (Classical.choose_spec
    ((u9SourceCutoff_spec hn hLambda).2.2 c K uIn hpar huIn hcut))

/-- RR-63A-CLOSE section 7(a): the scalar of the same selected X'. -/
noncomputable def u9SourceScalar : ℝ × ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    ((u9SourceCutoff_spec hn hLambda).2.2 c K uIn hpar huIn hcut)))

/-- RR-63A-CLOSE section 7(a,b): the selected source fields have the
full smooth existence/centre-data/uniqueness properties. These follow
from the landed uniform theorem, rather than extra node assumptions. -/
theorem u9Source_spec :
    let O := u9SourceLapse hn hLambda hpar huIn hcut
    let r := u9SourceRadius hn hLambda hpar huIn hcut
    let phi := u9SourceScalar hn hLambda hpar huIn hcut
    let D := regionK (c ^ 2) K uIn
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda D O r phi) ∧
      HasCenterData D (phiCenterLog c) O r phi ∧
      ContDiffOn ℝ ∞ O D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ phi D ∧
      ∀ O' r' phi' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Lambda D O' r' phi' →
        HasCenterData D (phiCenterLog c) O' r' phi' →
        EqOn O O' D ∧ EqOn r r' D ∧ EqOn phi phi' D :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    ((u9SourceCutoff_spec hn hLambda).2.2 c K uIn hpar huIn hcut)))

/-- RR-63A-CLOSE section 7: the enlarged background parameters are
in the compact parameter box. This is proved from the source n-to-c relation. -/
theorem u9Source_parameter {n : ℕ} {c Lambda : ℝ} (hn : 4 ≤ n)
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    (c ^ 2, (4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) ∈
      campaignParameters n Lambda := by
  simpa only [cEps, zEps, zC, sub_zero, one_mul] using
    u9Bg_parameters hn (Lambda := Lambda) hcn (eps := 0) (by norm_num) (by norm_num)
      (shift := 1) (by norm_num) le_rfl

end CriticalCollapse.MiscBGB
