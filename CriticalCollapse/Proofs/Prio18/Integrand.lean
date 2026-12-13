module

public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism

@[expose] public section
namespace CriticalCollapse.Prio18
open Set

/-- Graph node BNC-02(i),(iv):
the explicit cutoff is smooth on the positive parameter half-line. -/
theorem bnc02_cutoff_smooth (k : ℕ) :
    ContDiffOn ℝ k Elem.uEps (Ioi 0) := by
  unfold Elem.uEps
  exact (contDiffOn_const.rpow
    ((contDiffOn_const.div contDiffOn_id (fun ε hε => hε.ne')).neg)
    (fun _ _ => by norm_num)).neg

/-- Graph node BNC-02(iv): the actual
integral-coordinate Jacobian is jointly C3 in parameter and V on the
source domain. This derives the regularity from the background fields
and their positive radius slope. -/
theorem bnc02_integrand_regular {n : ℕ} {uIn V0 : ℝ} {U : Set ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hV0 : 0 < V0) (hU : U ⊆ Ioi (0:ℝ))
    (hm : MapsTo (fun p : ℝ × ℝ => (Elem.uEps p.1,p.2))
      (U ×ˢ Icc 0 V0) (B0.regionExt uIn V0))
    (hΩ : ContDiffOn ℝ 3 Ω (B0.regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (B0.regionExt uIn V0))
    (hΩpos : ∀ p ∈ B0.regionExt uIn V0, 0 < Ω p)
    (hrpos : ∀ p ∈ B0.regionExt uIn V0, 0 < partialV (B0.regionExt uIn V0) r p) :
    ContDiffOn ℝ 3
      (fun p : ℝ × ℝ => BnChainA.bnTildeJacobian n uIn V0 Ω r p.1 p.2)
      (U ×ˢ Icc 0 V0) ∧
    ∀ p ∈ U ×ˢ Icc 0 V0,
      0 < BnChainA.bnTildeJacobian n uIn V0 Ω r p.1 p.2 := by
  have hE : B0.regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [B0.regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hD : UniqueDiffOn ℝ (B0.regionExt uIn V0) := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hu : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Elem.uEps p.1) (U ×ˢ Icc 0 V0) :=
    (bnc02_cutoff_smooth 3).comp contDiffOn_fst (fun _ hp => hU hp.1)
  have huabs : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => |Elem.uEps p.1|) (U ×ˢ Icc 0 V0) :=
    hu.abs (fun p hp => (Elem.uEps_neg (hU hp.1)).ne)
  have hline := hu.prodMk (contDiffOn_snd (s := U ×ˢ Icc 0 V0))
  have hcΩ := hΩ.comp hline hm
  have hcR := (Calc.contDiffOn_partialV hD hr).comp hline hm
  have hcγ := hcΩ.div hcR (fun p hp => (hrpos _ (hm hp)).ne')
  have hpγ (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Icc 0 V0) :
      0 < Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2) :=
    div_pos (hΩpos _ (hm hp)) (hrpos _ (hm hp))
  have hbase : ContDiffOn ℝ 3 (fun p : ℝ × ℝ =>
      2*|Elem.uEps p.1|^(Elem.b0c n^2) /
        (Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)))
      (U ×ˢ Icc 0 V0) := (contDiffOn_const.mul
    (huabs.rpow_const_of_ne (fun p hp => abs_ne_zero.mpr (Elem.uEps_neg (hU hp.1)).ne))).div
      hcγ (fun p hp => (hpγ p hp).ne')
  have hbasepos (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Icc 0 V0) :
      0 < 2*|Elem.uEps p.1|^(Elem.b0c n^2) /
        (Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)) :=
    div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg (hU hp.1)).ne) _)) (hpγ p hp)
  exact ⟨hbase.rpow (by fun_prop) (fun p hp => (hbasepos p hp).ne'),
    fun p hp => Real.rpow_pos_of_pos (hbasepos p hp) _⟩

end CriticalCollapse.Prio18
