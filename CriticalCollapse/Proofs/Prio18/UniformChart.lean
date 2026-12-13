module

public import CriticalCollapse.Proofs.Prio18.UniformJets

@[expose] public section
namespace CriticalCollapse.Prio18
open Set Filter Topology YClass

/-- Graph node BNC-02(iv): a positive
C3 integrand on the source parameter/coordinate domain gives uniformly
bounded C4 integral charts and their actual inverses on a compact
parameter range. No higher chart bound is assumed. -/
theorem bnc02_uniform_integral_charts {U : Set ℝ} {a b H : ℝ}
    (hab : a ≤ b) (hH : 0 < H) (hU : UniqueDiffOn ℝ U)
    (hJ : Icc a b ⊆ U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 3 g (U ×ˢ Icc 0 H))
    (hpos : ∀ p ∈ U ×ˢ Icc 0 H, 0 < g p) :
    let F := fun ε v => ∫ t in (0:ℝ)..v, g (ε,t)
    let G := fun ε => Function.invFunOn (F ε) (Icc 0 H)
    ∃ C ≥ (1:ℝ), ∀ ε ∈ Icc a b,
      0 < F ε H ∧
      ContDiffOn ℝ 4 (F ε) (Icc 0 H) ∧
      ContDiffOn ℝ 4 (G ε) (Icc 0 (F ε H)) ∧
      ckNorm 4 H (F ε) + ckNorm 4 (F ε H) (G ε) ≤ C := by
  let D := U ×ˢ Icc (0:ℝ) H
  let J := Icc a b
  let I := Icc (0:ℝ) H
  let F := fun ε v => ∫ t in (0:ℝ)..v, g (ε,t)
  let G := fun ε => Function.invFunOn (F ε) I
  have hI := uniqueDiffOn_Icc hH
  have hD : UniqueDiffOn ℝ D := hU.prod hI
  have hm : J ×ˢ I ⊆ D := fun _ hp => ⟨hJ hp.1,hp.2⟩
  have hK : IsCompact (J ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hgSlice (ε : ℝ) (hε : ε ∈ J) :
      ContDiffOn ℝ 3 (fun v => g (ε,v)) I :=
    hg.comp (by fun_prop) (fun _ hv => ⟨hJ hε,hv⟩)
  have chart (ε : ℝ) (hε : ε ∈ J) :=
    P66ExtB.integralCoordinate_chart (a := 0) le_rfl hH (hgSlice ε hε)
      (fun v hv => hpos _ ⟨hJ hε,hv⟩)
  have hFpos (ε : ℝ) (hε : ε ∈ J) : 0 < F ε H := by
    simpa only [intervalIntegral.integral_same] using (chart ε hε).2.1
  have hchart (ε : ℝ) (hε : ε ∈ J) :
      ContDiffOn ℝ 4 (F ε) I ∧ MapsTo (G ε) (Icc 0 (F ε H)) I ∧
      ContDiffOn ℝ 4 (G ε) (Icc 0 (F ε H)) ∧
      (∀ v ∈ I, derivWithin (F ε) I v = g (ε,v)) ∧
      (∀ w ∈ Icc 0 (F ε H), derivWithin (G ε) (Icc 0 (F ε H)) w =
        (g (ε,G ε w))⁻¹) := by
    have hc := chart ε hε
    dsimp only at hc
    simp only [intervalIntegral.integral_same] at hc
    exact ⟨hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.2⟩
  have hl : ContDiffOn ℝ 3 (fun p => -Real.log (g p)) D :=
    (hg.log (fun p hp => (hpos p hp).ne')).neg
  obtain ⟨B,hB,hgb⟩ := bnc02_uniform_slice_jets hD hI hK hm hg
  obtain ⟨L,hL,hlb⟩ := bnc02_uniform_slice_jets hD hI hK hm hl
  obtain ⟨K0,hK0⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn.inv₀ (fun p hp => (hpos p hp).ne')).mono hm)
  let K := max 1 K0
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKnon : 0 ≤ K := le_trans (by norm_num) hK1
  have hLnon : 0 ≤ L := le_trans (by norm_num) hL
  have hInv (ε : ℝ) (hε : ε ∈ J) (v : ℝ) (hv : v ∈ I) :
      |(g (ε,v))⁻¹| ≤ K :=
    (show |(g (ε,v))⁻¹| ≤ K0 by
      simpa only [Real.norm_eq_abs,Pi.inv_apply] using hK0 (ε,v) ⟨hε,hv⟩).trans (le_max_right _ _)
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (J ×ˢ I) :=
    BnChainA.bnc02_primitive_joint_continuous (f := fun ε v => g (ε,v)) hab hH.le
      (hg.continuousOn.mono hm)
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn hFcont
  let Q := max H (max K (max (K^2*L)
    (max (K^3*(2*L^2+L)) (K^4*(6*L^3+7*L^2+L)))))
  have hQK : K ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQ0 : 0 ≤ Q := hKnon.trans hQK
  have hQH : H ≤ Q := le_max_left _ _
  have hQ2 : K^2*L ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hQ3 : K^3*(2*L^2+L) ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hQ4 : K^4*(6*L^3+7*L^2+L) ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨max 1 (max N B + Q),le_max_left _ _,?_⟩
  intro ε hε
  obtain ⟨hF,hMap,hG,hFd,hGd⟩ := hchart ε hε
  let S := Icc (0:ℝ) (F ε H)
  let l := fun v => -Real.log (g (ε,v))
  have hlSlice : ContDiffOn ℝ 3 l I := hl.comp (by fun_prop)
    (fun _ hv => ⟨hJ hε,hv⟩)
  have hFirst : ∀ w ∈ S, derivWithin (G ε) S w = Real.exp (0+1*l (G ε w)) := by
    intro w hw
    rw [hGd w hw]
    simp only [zero_add,one_mul,l,Real.exp_neg,
      Real.exp_log (hpos (ε,G ε w) ⟨hJ hε,hMap hw⟩)]
  have hJb : ∀ w ∈ S, |derivWithin (G ε) S w| ≤ K := by
    intro w hw
    rw [hGd w hw]
    exact hInv ε hε _ (hMap hw)
  have hIds := P66ExtB.inverseJacobian_secondThird (uniqueDiffOn_Icc (hFpos ε hε))
    hI (hG.of_le (by norm_num)) (hlSlice.of_le (by norm_num)) hMap hFirst
  have hFourth := BnChainA.bnc02_inverse_fourth_bound
    (uniqueDiffOn_Icc (hFpos ε hε)) hI hG hlSlice hMap hFirst
    (by norm_num : |(1:ℝ)| ≤ 1) hLnon hJb
    (fun j _ hj v hv => hlb ε hε j hj v hv)
  have hGb : ckNorm 4 (F ε H) (G ε) ≤ Q := by
    apply ckNorm_le hQ0
    intro j hj w hw
    interval_cases j
    · simpa only [iteratedDerivWithin_zero,abs_of_nonneg (hMap hw).1] using
        (hMap hw).2.trans hQH
    · simpa only [iteratedDerivWithin_one] using (hJb w hw).trans hQK
    · rw [(hIds w hw).1]
      simp only [one_mul,abs_mul,abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hJb w hw) 2)
        (by simpa only [iteratedDerivWithin_one] using hlb ε hε 1 (by omega) _ (hMap hw))
        (abs_nonneg _) (sq_nonneg _)).trans hQ2
    · rw [(hIds w hw).2]
      simp only [one_mul,mul_one,abs_mul,abs_pow]
      have h1 : |derivWithin l I (G ε w)| ≤ L := by
        simpa only [iteratedDerivWithin_one] using hlb ε hε 1 (by omega) _ (hMap hw)
      have h2 := hlb ε hε 2 (by omega) _ (hMap hw)
      have hs : |2*(derivWithin l I (G ε w))^2+iteratedDerivWithin 2 l I (G ε w)| ≤ 2*L^2+L := by
        calc
          _ ≤ |2*(derivWithin l I (G ε w))^2|+|iteratedDerivWithin 2 l I (G ε w)| := abs_add_le _ _
          _ ≤ 2*L^2+L := by
            simpa only [abs_mul,abs_pow,show |(2:ℝ)|=2 by norm_num] using
              add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by norm_num)) h2
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hJb w hw) 3) hs
        (abs_nonneg _) (pow_nonneg hKnon _)).trans hQ3
    · exact (hFourth w hw).trans hQ4
  have hFb : ckNorm 4 H (F ε) ≤ max N B := by
    apply ckNorm_le ((le_trans (by norm_num) hB).trans (le_max_right _ _))
    intro j hj v hv
    cases j with
    | zero =>
      exact (show |F ε v| ≤ N by simpa only [Real.norm_eq_abs] using hN (ε,v) ⟨hε,hv⟩).trans (le_max_left _ _)
    | succ j =>
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hFd hv]
      exact (hgb ε hε j (by omega) v hv).trans (le_max_right _ _)
  exact ⟨hFpos ε hε,hF,hG,(add_le_add hFb hGb).trans (le_max_right _ _)⟩

end CriticalCollapse.Prio18
