module

public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set

/-- Source P63-65-RERUNS L172–176: the compact parameter set
`(c',z',n')`, with `n' = 1/(2(1-c'^2))` and the source squared-c range. -/
def rrCompactParameters (c z epsMax : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | c^2*(1-epsMax)^2 ≤ p.1^2 ∧ p.1^2 ≤ c^2 ∧
    z-1 ≤ p.2.1 ∧ p.2.1 ≤ z ∧ p.2.2 = 1/(2*(1-p.1^2))}

/-- Graph node RR-P, P8 (P63-65-RERUNS L172–176): the literal
three-parameter source set is compact; the real effective index does not
introduce a singularity because the squared-c upper endpoint is below one. -/
theorem rrP_parameterSetCompact {c z epsMax : ℝ} (hc : c^2 < 1) :
    IsCompact (rrCompactParameters c z epsMax) := by
  let S : Set (ℝ × ℝ) :=
    {q | c^2*(1-epsMax)^2 ≤ q.1^2 ∧ q.1^2 ≤ c^2 ∧ z-1 ≤ q.2 ∧ q.2 ≤ z}
  have hSclosed : IsClosed S := by
    exact (isClosed_le continuous_const (continuous_fst.pow 2)).inter
      ((isClosed_le (continuous_fst.pow 2) continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hScompact : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSclosed
    intro q hq
    have hsq : q.1^2 ≤ |c|^2 := by simpa only [sq_abs] using hq.2.1
    have habs : |q.1| ≤ |c| := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      (by simpa only [sq_abs] using hsq)
    exact ⟨abs_le.mp habs,⟨hq.2.2.1,hq.2.2.2⟩⟩
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1,q.2,1/(2*(1-q.1^2)))
  have hf : ContinuousOn f S := by
    apply continuousOn_fst.prodMk
    apply continuousOn_snd.prodMk
    apply continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_fst.pow 2)))
    intro q hq
    have hlt : q.1^2 < 1 := hq.2.1.trans_lt hc
    exact (mul_pos (by norm_num) (sub_pos.mpr hlt)).ne'
  have himage : f '' S = rrCompactParameters c z epsMax := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,rfl⟩
    · intro hp
      refine ⟨(p.1,p.2.1),⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩,?_⟩
      exact Prod.ext rfl (Prod.ext rfl hp.2.2.2.2.symm)
  rw [← himage]
  exact hScompact.image_of_continuousOn hf

/-- Graph node RR-P, P8(d) (P63-65-RERUNS L172–176): a bounded
coefficient and a positive uniform exponent margin give one explicit positive
smallness threshold, before the exponent, coefficient and cone size vary. -/
theorem rrP_uniformPowerThreshold {M delta : ℝ} (hM : 1 ≤ M) (hd : 0 < delta) :
    ∃ U > 0, U ≤ 1 ∧ ∀ C m t : ℝ, |C| ≤ M → delta ≤ m →
      0 ≤ t → t ≤ U → |C| * t^m ≤ 1/2 := by
  let U : ℝ := (1/(2*M))^(1/delta)
  have hMp : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hbase : 0 < 1/(2*M) := by positivity
  have hbase1 : 1/(2*M) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hU : 0 < U := Real.rpow_pos_of_pos hbase _
  have hU1 : U ≤ 1 := Real.rpow_le_one hbase.le hbase1 (by positivity)
  have hUd : U^delta = 1/(2*M) := by
    rw [← Real.rpow_mul hbase.le,one_div_mul_cancel hd.ne',Real.rpow_one]
  refine ⟨U,hU,hU1,?_⟩
  intro C m t hC hm ht htU
  have hmp : 0 < m := hd.trans_le hm
  have hp : t^m ≤ U^delta := by
    calc
      _ ≤ U^m := Real.rpow_le_rpow ht htU hmp.le
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hU hU1 hm
  calc
    |C| * t^m ≤ M*U^delta := mul_le_mul hC hp (Real.rpow_nonneg ht _) hMp.le
    _ = 1/2 := by rw [hUd]; field_simp

/-- Graph node RR-P, P8 (P63-65-RERUNS L172–176): every continuous
source coefficient and positive continuous source margin on the literal
compact parameter set have uniform coefficient/margin bounds and a single
positive power-smallness threshold. All three witnesses precede the varying
parameters and cone sizes. Finite compositions of the source continuous
generators are applications of this criterion. -/
theorem rrP_compactUniformity {c z epsMax : ℝ} (hc : c^2 < 1)
    (he0 : 0 ≤ epsMax) (he1 : epsMax ≤ 1)
    (C m : ℝ × ℝ × ℝ → ℝ)
    (hC : ContinuousOn C (rrCompactParameters c z epsMax))
    (hm : ContinuousOn m (rrCompactParameters c z epsMax))
    (hmp : ∀ p ∈ rrCompactParameters c z epsMax, 0 < m p) :
    ∃ M ≥ 1, ∃ delta > 0, ∃ U > 0, U ≤ 1 ∧
      ∀ p ∈ rrCompactParameters c z epsMax,
        |C p| ≤ M ∧ delta ≤ m p ∧
        ∀ t ∈ Icc (0 : ℝ) U, |C p| * t^(m p) ≤ 1/2 := by
  let S := rrCompactParameters c z epsMax
  have hSc : IsCompact S := rrP_parameterSetCompact hc
  have hne : S.Nonempty := by
    refine ⟨(c,z,1/(2*(1-c^2))),?_⟩
    have heSq : (1-epsMax)^2 ≤ 1 := by nlinarith
    exact ⟨by nlinarith [sq_nonneg c],le_rfl,by linarith,le_rfl,rfl⟩
  obtain ⟨p,hp,hmax⟩ := hSc.exists_isMaxOn hne hC.abs
  obtain ⟨q,hq,hmin⟩ := hSc.exists_isMinOn hne hm
  let M := max 1 |C p|
  have hM : 1 ≤ M := le_max_left _ _
  have hd : 0 < m q := hmp q hq
  obtain ⟨U,hU,hU1,HU⟩ := rrP_uniformPowerThreshold hM hd
  refine ⟨M,hM,m q,hd,U,hU,hU1,?_⟩
  intro r hr
  have hCr : |C r| ≤ M := (hmax hr).trans (le_max_right _ _)
  have hmr : m q ≤ m r := hmin hr
  exact ⟨hCr,hmr,fun t ht => HU _ _ _ hCr hmr ht.1 ht.2⟩

end CriticalCollapse.RrChainA
