module

public import CriticalCollapse.Proofs.Riabc272.Constants
public import Mathlib

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Riabc272

/-- RR-63A-CLOSE L214: C_W=sqrt(C_E)(|Lambda|+1). -/
noncomputable def weightedConstant (Λ d K : ℝ) : ℝ :=
  Real.sqrt (energyConstant Λ d K)*(|Λ|+1)

/-- RR-63A-CLOSE L224–227: the incoming scalar constant before the
parameter-box bound (1-d)^(-1)<=2n is applied. -/
noncomputable def scalarUConstant (Λ d K : ℝ) : ℝ :=
  2*radiusConstant Λ d/(1-d)+8*weightedConstant Λ d K+Real.sqrt (energyConstant Λ d K)

/-- RR-63A-CLOSE L227: C' in the outgoing scalar estimate. -/
noncomputable def scalarVConstant (Λ d K : ℝ) : ℝ :=
  8*weightedConstant Λ d K+Real.sqrt (energyConstant Λ d K)

/-- RR-63A-CLOSE L233–244: coefficient of X^d in the separated lapse
majorant, using the proved slightly larger preliminary bound Omega²<=3X^d. -/
noncomputable def lapseKernelA (Λ d K : ℝ) : ℝ :=
  2*radiusConstant Λ d*(1+scalarUConstant Λ d K)+(3/2)*|Λ|

/-- RR-63A-CLOSE L233–244: coefficient of |u|^(delta-1) in the
separated lapse majorant. -/
noncomputable def lapseKernelB (Λ d K : ℝ) : ℝ :=
  (1+scalarUConstant Λ d K)*scalarVConstant Λ d K

/-- RR-63A-CLOSE L239: the incoming integrated lapse coefficient,
retaining delta^(-1) before the compact-parameter bound. The cosmological
coefficient is rounded upwards as in lapseKernelA. -/
noncomputable def lapseVConstant (Λ d K : ℝ) : ℝ :=
  lapseKernelA Λ d K*K^(1/2-d)+lapseKernelB Λ d K/((1-d)*(3+2*d)/2)+2*scalarUConstant Λ d K

/-- RR-63A-CLOSE L245: the outgoing integrated lapse coefficient,
retaining (1-d)^(-1) before the compact-parameter bound. -/
noncomputable def lapseUConstant (Λ d K : ℝ) : ℝ :=
  lapseKernelA Λ d K/(1-d)+lapseKernelB Λ d K+2*scalarUConstant Λ d K

/-- Graph node RR-63A-C1, constant signs (RR-63A-CLOSE L258–260):
all coefficients in the scalar and lapse chain are nonnegative. -/
theorem rr63aC1_constants_nonneg {Λ d K : ℝ} (hd : 3/4 ≤ d) (hd1 : d < 1) (hK : 0 < K) :
    0 ≤ weightedConstant Λ d K ∧ 0 ≤ scalarUConstant Λ d K ∧
    0 ≤ scalarVConstant Λ d K ∧ 0 ≤ lapseKernelA Λ d K ∧
    0 ≤ lapseKernelB Λ d K ∧ 0 ≤ lapseVConstant Λ d K ∧ 0 ≤ lapseUConstant Λ d K := by
  have hR : 0 ≤ radiusConstant Λ d := by unfold radiusConstant; positivity
  have hd0 : 0 < 1-d := by linarith
  have hδ : 0 < (1-d)*(3+2*d)/2 := by positivity
  unfold lapseUConstant lapseVConstant lapseKernelA lapseKernelB scalarUConstant scalarVConstant weightedConstant
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> positivity

/-- Graph node RR-63A-C1, compact-parameter constants (RR-63A-CLOSE
L258–260): the explicit coefficients vary continuously on the admissible
(d,K) set. This is the source justification for a common C(n,|Lambda|). -/
theorem rr63aC1_constants_continuous (Λ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => weightedConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => scalarUConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => scalarVConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => lapseVConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ => lapseUConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
  obtain ⟨hR,hE,_⟩ := riaBc_constants_continuous Λ
  have hW : ContinuousOn (fun p : ℝ × ℝ => weightedConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
    exact hE.sqrt.mul_const (|Λ|+1)
  have hU : ContinuousOn (fun p : ℝ × ℝ => scalarUConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
    exact (((hR.const_mul 2).div (continuousOn_const.sub continuousOn_fst)
      (fun p hp => by change 1-p.1 ≠ 0; linarith [hp.2.1])).add (hW.const_mul 8)).add hE.sqrt
  have hV : ContinuousOn (fun p : ℝ × ℝ => scalarVConstant Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
    exact (hW.const_mul 8).add hE.sqrt
  have hA : ContinuousOn (fun p : ℝ × ℝ => lapseKernelA Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by
    exact ((hR.const_mul 2).mul (continuousOn_const.add hU)).add continuousOn_const
  have hB : ContinuousOn (fun p : ℝ × ℝ => lapseKernelB Λ p.1 p.2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} :=
    (continuousOn_const.add hU).mul hV
  have hPow : ContinuousOn (fun p : ℝ × ℝ => p.2^(1/2-p.1)) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} :=
    continuousOn_snd.rpow (continuousOn_const.sub continuousOn_fst)
      (fun p hp => Or.inl hp.2.2.ne')
  have hδc : ContinuousOn (fun p : ℝ × ℝ => (1-p.1)*(3+2*p.1)/2) {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} :=
    ((continuousOn_const.sub continuousOn_fst).mul
      (continuousOn_const.add (continuousOn_fst.const_mul 2))).div_const 2
  have hδne (p : ℝ × ℝ) (hp : p ∈ {p : ℝ × ℝ | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2}) :
      (1-p.1)*(3+2*p.1)/2 ≠ 0 := by
    have hd : 0 < 1-p.1 := by linarith [hp.2.1]
    have hbase : 0 < 3+2*p.1 := by linarith [hp.1]
    exact (div_pos (mul_pos hd hbase) (by norm_num)).ne'
  exact ⟨hW,hU,hV,((hA.mul hPow).add (hB.div hδc hδne)).add (hU.const_mul 2),
    (((hA.div (continuousOn_const.sub continuousOn_fst)
      (fun p hp => by change 1-p.1 ≠ 0; linarith [hp.2.1])).add hB).add (hU.const_mul 2))⟩

end CriticalCollapse.Rij276
