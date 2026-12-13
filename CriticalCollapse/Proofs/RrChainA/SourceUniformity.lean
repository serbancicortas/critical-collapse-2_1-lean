module

public import CriticalCollapse.Proofs.RrChainA.ParameterUniformity

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set

/-- RR-P8 (P63-65-RERUNS L172–176): the source coefficient factors,
including the power integral denominator, are continuous on the actual
compact parameter set. The positive margin gives one smallness threshold
for the whole family. -/
theorem rrP_sourceUniformity {c z epsMax Λ : ℝ}
    (hc : c ≠ 0) (hc1 : c^2 < 1) (hΛ : Λ < 0)
    (he0 : 0 ≤ epsMax) (he1 : epsMax < 1)
    {a m : ℝ × ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (rrCompactParameters c z epsMax))
    (ha1 : ∀ p ∈ rrCompactParameters c z epsMax, a p ≠ 1)
    (hm : ContinuousOn m (rrCompactParameters c z epsMax))
    (hmp : ∀ p ∈ rrCompactParameters c z epsMax, 0 < m p) :
    let S := rrCompactParameters c z epsMax
    let C := fun p : ℝ × ℝ × ℝ =>
      1+|Λ|^(1/p.1^2)+|Λ|^(-1/p.1^2)+(4 : ℝ)^p.2.1+|1-a p|⁻¹
    ContinuousOn C S ∧
    ∃ M ≥ 1, ∃ delta > 0, ∃ U > 0, U ≤ 1 ∧
      ∀ p ∈ S, C p ≤ M ∧ delta ≤ m p ∧
        ∀ t ∈ Icc (0 : ℝ) U, C p*t^(m p) ≤ 1/2 := by
  intro S C
  have hbase (p : ℝ × ℝ × ℝ) (hp : p ∈ S) : p.1^2 ≠ 0 := by
    have hmin : 0 < c^2*(1-epsMax)^2 :=
      mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos (sub_pos.mpr he1))
    exact (hmin.trans_le hp.1).ne'
  have hpow : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1^2) S :=
    continuousOn_fst.pow 2
  have hPlus : ContinuousOn (fun p : ℝ × ℝ × ℝ => 1/p.1^2) S :=
    continuousOn_const.div hpow hbase
  have hMinus : ContinuousOn (fun p : ℝ × ℝ × ℝ => (-1 : ℝ)/p.1^2) S :=
    continuousOn_const.div hpow hbase
  have hΛp : |Λ| ≠ 0 := abs_ne_zero.mpr hΛ.ne
  have hplus : ContinuousOn (fun p : ℝ × ℝ × ℝ => |Λ|^(1/p.1^2)) S :=
    continuousOn_const.rpow hPlus (fun _ _ => Or.inl hΛp)
  have hminus : ContinuousOn (fun p : ℝ × ℝ × ℝ => |Λ|^(-1/p.1^2)) S :=
    continuousOn_const.rpow hMinus (fun _ _ => Or.inl hΛp)
  have hfour : ContinuousOn (fun p : ℝ × ℝ × ℝ => (4 : ℝ)^p.2.1) S :=
    continuousOn_const.rpow (continuous_fst.comp continuous_snd).continuousOn
      (fun _ _ => Or.inl (by norm_num))
  have hInv : ContinuousOn (fun p : ℝ × ℝ × ℝ => |1-a p|⁻¹) S :=
    (continuousOn_const.sub ha).abs.inv₀ (fun p hp => abs_ne_zero.mpr (sub_ne_zero.mpr (ha1 p hp).symm))
  have hC : ContinuousOn C S :=
    (((continuousOn_const.add hplus).add hminus).add hfour).add hInv
  refine ⟨hC,?_⟩
  obtain ⟨M,hM,delta,hdelta,U,hU,hU1,H⟩ := rrP_compactUniformity hc1 he0 he1.le C m hC hm hmp
  refine ⟨M,hM,delta,hdelta,U,hU,hU1,?_⟩
  intro p hp
  have hCp : 0 ≤ C p := by dsimp [C]; positivity
  simpa only [abs_of_nonneg hCp] using H p hp

end CriticalCollapse.RrChainA
