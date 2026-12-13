module

public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology RiiEps
open scoped ContDiff

/-- BNC-01 (manuscript L.2585): the explicit
inverse of the source V-to-V-epsilon power coordinate on V-epsilon<0. -/
noncomputable def bnc01FirstInverse (n ε W : ℝ) : ℝ :=
  -(-W)^(1/(1+(2*n-1)*ε*(2-ε)))

/-- Graph node BNC-01, positivity of the actual first-strip exponent
(manuscript L.2585). -/
theorem bnc01_first_exponent_pos {n ε : ℝ} (hn : 4 ≤ n)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) : 0 < 1+(2*n-1)*ε*(2-ε) := by
  have hc : 0 ≤ 2*n-1 := by linarith
  have ht : 0 ≤ 2-ε := by linarith
  have hprod : 0 ≤ (2*n-1)*ε*(2-ε) := mul_nonneg (mul_nonneg hc hε) ht
  linarith

/-- Graph node BNC-01, joint smoothness of both actual power maps
(manuscript L.2585). This supplies uniform
higher chart derivatives on compact epsilon ranges, beyond a bound
for the first Jacobian alone. -/
theorem bnc01_first_joint_smooth {n : ℝ} (hn : 4 ≤ n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => firstChartCoordinate n p.1 p.2)
      (Ioo 0 1 ×ˢ Iio 0) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => bnc01FirstInverse n p.1 p.2)
      (Ioo 0 1 ×ˢ Iio 0) := by
  have hb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => -p.2) (Ioo 0 1 ×ˢ Iio 0) := by fun_prop
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1+(2*n-1)*p.1*(2-p.1))
      (Ioo 0 1 ×ˢ Iio 0) := by fun_prop
  refine ⟨(hb.rpow hq (fun p hp => (neg_pos.mpr hp.2).ne')).neg,?_⟩
  exact (hb.rpow (contDiffOn_const.div hq (fun p hp =>
    (bnc01_first_exponent_pos hn hp.1.1.le hp.1.2.le).ne'))
      (fun p hp => (neg_pos.mpr hp.2).ne')).neg

/-- Graph node BNC-01, both inverse identities for the actual
epsilon power chart (manuscript L.2585). -/
theorem bnc01_first_inverse_identities {n ε V : ℝ} (hn : 4 ≤ n)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hV : V < 0) :
    bnc01FirstInverse n ε (firstChartCoordinate n ε V)=V ∧
    firstChartCoordinate n ε (bnc01FirstInverse n ε V)=V := by
  have hq := (bnc01_first_exponent_pos hn hε hε1).ne'
  have hv : 0 ≤ -V := (neg_pos.mpr hV).le
  constructor
  · unfold bnc01FirstInverse firstChartCoordinate
    rw [neg_neg,one_div,Real.rpow_rpow_inv hv hq,neg_neg]
  · unfold bnc01FirstInverse firstChartCoordinate
    rw [neg_neg,one_div,Real.rpow_inv_rpow hv hq,neg_neg]

/-- Graph node BNC-01, actual epsilon power-chart diffeomorphism
(manuscript L.2585). The explicit inverse
and positive derivative are derived, including closed endpoints. -/
theorem bnc01_first_diffeomorphism {n ε A B : ℝ} (hn : 4 ≤ n)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hAB : A < B) (hB : B < 0) :
    DoubleNull.IsIncrDiffeoOn 4 (firstChartCoordinate n ε) (bnc01FirstInverse n ε)
      (Icc A B) (Icc (firstChartCoordinate n ε A) (firstChartCoordinate n ε B)) := by
  let F := firstChartCoordinate n ε
  let G := bnc01FirstInverse n ε
  have hf : ContDiffOn ℝ 4 F (Icc A B) := first_chart_coordinate_contDiffOn hB
  have hp : ∀ V ∈ Icc A B, 0 < derivWithin F (Icc A B) V := by
    intro V hV
    rw [(first_chart_coordinate_hasDerivAt (hV.2.trans_lt hB)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hAB V hV)]
    unfold firstChartFactor
    exact mul_pos (bnc01_first_exponent_pos hn hε hε1)
      (Real.rpow_pos_of_pos (neg_pos.mpr (hV.2.trans_lt hB)) _)
  have hd := (bnc01_compact_diffeomorphism hAB hf hp).1
  have he : EqOn G (Function.invFunOn F (Icc A B)) (Icc (F A) (F B)) := by
    intro W hW
    have hmem := hd.mapsTo_inv hW
    have hi := hd.rightInvOn hW
    calc
      G W = G (F (Function.invFunOn F (Icc A B) W)) := congrArg G hi.symm
      _ = Function.invFunOn F (Icc A B) W :=
        (bnc01_first_inverse_identities hn hε hε1 (hmem.2.trans_lt hB)).1
  exact {
    ordConnected := hd.ordConnected
    ordConnected' := hd.ordConnected'
    nontrivial := hd.nontrivial
    mapsTo := hd.mapsTo
    mapsTo_inv := fun W hW => by
      change G W ∈ Icc A B
      rw [he hW]
      exact hd.mapsTo_inv hW
    leftInvOn := fun V hV => (bnc01_first_inverse_identities hn hε hε1 (hV.2.trans_lt hB)).1
    rightInvOn := fun W hW => by
      change F (G W)=W
      rw [he hW]
      exact hd.rightInvOn hW
    contDiffOn := hf
    contDiffOn_inv := hd.contDiffOn_inv.congr he
    strictMonoOn := hd.strictMonoOn }

/-- Graph node BNC-01, common compact negative range for all
epsilon-chart images. Compactness supplies
both margins; epsilon independence alone would not supply them. -/
theorem bnc01_first_common_range {n a b A B : ℝ} (hn : 4 ≤ n)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hAB : A < B) (hB : B < 0) :
    ∃ L R : ℝ, L < R ∧ R < 0 ∧ ∀ ε ∈ Icc a b, ∀ V ∈ Icc A B,
      firstChartCoordinate n ε V ∈ Icc L R := by
  let K := Icc a b ×ˢ Icc A B
  let F := fun p : ℝ × ℝ => firstChartCoordinate n p.1 p.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(a,A),⟨le_rfl,hab⟩,le_rfl,hAB.le⟩
  have hsub : K ⊆ Ioo (0:ℝ) 1 ×ˢ Iio 0 :=
    fun p hp => ⟨⟨ha.trans_le hp.1.1,hp.1.2.trans_lt hb⟩,hp.2.2.trans_lt hB⟩
  have hc : ContinuousOn F K := (bnc01_first_joint_smooth hn).1.continuousOn.mono hsub
  obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  have hFp : F p < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos
    (neg_pos.mpr (hp.2.2.trans_lt hB)) _)
  have hmin : -|C|-1 < F p/2 := by
    have ht := hC p hp
    rw [Real.norm_eq_abs] at ht
    linarith [le_abs_self C,(abs_le.mp ht).1]
  refine ⟨-|C|-1,F p/2,hmin,by linarith,?_⟩
  intro ε hε V hV
  have hmem : (ε,V) ∈ K := ⟨hε,hV⟩
  have hlo := hC (ε,V) hmem
  rw [Real.norm_eq_abs] at hlo
  exact ⟨by linarith [(abs_le.mp hlo).1,le_abs_self C],
    (hmax hmem).trans (by linarith)⟩

end CriticalCollapse.BnChainA
