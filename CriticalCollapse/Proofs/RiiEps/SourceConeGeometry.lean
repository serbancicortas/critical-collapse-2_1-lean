module

public import CriticalCollapse.Proofs.RiiEps.BackgroundIdentification
public import CriticalCollapse.Proofs.RiiEps.SourceJacobian

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-CIN (source L.2389, L.2585), geometry helper:
the literal perturbed matching curve is strictly increasing on negative u.
This follows from its real power formula, without integer smoothness at zero. -/
theorem source_curve_strictMono {c L : ℝ} (hc : 0 < c) (hL : L < 0) :
    StrictMonoOn (vCurve c L) (Iio 0) := by
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have hexp : 1+alphaC c/c^2 = c^2+2 := by
    unfold alphaC
    field_simp [hc.ne']
    <;> ring
  intro u hu v hv huv
  have habs : |v| < |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith
  have hp := Real.rpow_lt_rpow (abs_nonneg v) habs (by positivity : 0 < c^2+2)
  unfold vCurve
  rw [hexp]
  unfold zC
  have hcoef : 0 < (4 : ℝ)^(-2-1/(2*c^2))*|L|^(1/c^2) := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
  nlinarith only [mul_lt_mul_of_pos_left hp hcoef]

/-- Graph nodes RIIE1-CIN and RIIE2-CIN (source L.2389, L.2585),
actual moving first-strip endpoints. The incoming-cone threshold is chosen
before the cone; one explicit positive epsilon cutoff is then fixed before
epsilon. Endpoint order, the negative chart range and inverse-coordinate
containment in the fixed physical half-cone all follow internally. -/
theorem source_first_cone_geometry (n : ℕ) (hn : 4 ≤ n)
    (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∃ E > 0, E ≤ 1/16 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ E →
        let a := B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L uIn)
        let b := sourceStripEndpoint n L eps
        (-1 : ℝ) ≤ a ∧ a < b ∧ b < 0 ∧
        (∀ V ∈ Icc a b, B0.b0vOfV n V ∈ Icc (uIn/2) 0) := by
  obtain ⟨U0,hU0,hU01,hinterval⟩ := source_matching_interval_subset n hn L hL
  refine ⟨U0,hU0,hU01,?_⟩
  intro uIn hu0 hu
  obtain ⟨hEcut,hcut⟩ := source_cutoff_after_cone hu
  let Ecut := Real.log 2/(|Real.log (-uIn)| +1)
  refine ⟨min (1/16) Ecut,lt_min (by norm_num) hEcut,min_le_left _ _,?_⟩
  intro eps heps hepsE a b
  have heps16 : eps ≤ 1/16 := hepsE.trans (min_le_left _ _)
  have hecut : eps ≤ Ecut := hepsE.trans (min_le_right _ _)
  obtain ⟨huCut,hcut0⟩ := hcut eps heps hecut
  let c := (1-eps)*Elem.b0c n
  let vLeft := vCurve c L uIn
  let vRight := vCurve c L (sourceConeCutoff eps)
  have hc : 0 < c := mul_pos (by linarith) (Elem.b0Par_c_pos n hn)
  have hcurve := source_curve_strictMono hc hL
  have hvLR : vLeft < vRight := hcurve hu hcut0 huCut
  have hvR : vRight < 0 := by
    unfold vRight vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr hcut0.ne) _))
  have hvL : vLeft < 0 := hvLR.trans hvR
  have hvl : vLeft ∈ Icc (uIn/2) 0 := hinterval uIn hu0 hu eps heps heps16 ⟨le_rfl,hvLR.le⟩
  have haeq : a = B0.b0Vchart n vLeft := rfl
  have hbeq : b = B0.b0Vchart n vRight := rfl
  have hab : a < b := (B0.b0Vchart_lt_iff (by omega : 1 ≤ n) hvL hvR).2 hvLR
  have hb : b < 0 := B0.b0Vchart_neg hvR
  have ha : -1 ≤ a := by
    have hv1 : |vLeft| ≤ 1 := by
      rw [abs_of_neg hvL]
      linarith [hvl.1,hu0,hU01]
    have hpow := Real.rpow_le_one (abs_nonneg vLeft) hv1 (B0.chartExp_pos (by omega : 1 ≤ n)).le
    change -1 ≤ -|vLeft|^(1/(2*(n : ℝ)))
    linarith
  refine ⟨ha,hab,hb,?_⟩
  intro V hV
  have hV0 : V < 0 := hV.2.trans_lt hb
  have hvinv : B0.b0Vchart n (B0.b0vOfV n V) = V := B0.b0Vchart_b0vOfV (n := n) (by omega : 1 ≤ n) hV0
  have hvinv0 : B0.b0vOfV n V < 0 := B0.b0vOfV_neg hV0
  have hv : B0.b0vOfV n V ∈ Icc vLeft vRight := by
    constructor
    · apply (B0.b0Vchart_le_iff (n := n) (by omega : 1 ≤ n) hvL hvinv0).1
      rw [hvinv]
      exact hV.1
    · apply (B0.b0Vchart_le_iff (n := n) (by omega : 1 ≤ n) hvinv0 hvR).1
      rw [hvinv]
      exact hV.2
  exact hinterval uIn hu0 hu eps heps heps16 hv

/-- Graph node RIIE1-CIN (review C-BG), fixed margin transfer to the
actual negative integer-V interval. The physical inverse chart is proved
internally, so no identification of the two background radii is assumed. -/
theorem background_margin_in_integer_chart {n : ℕ} (hn : 1 ≤ n)
    {uIn V0 d a b : ℝ} {r : ℝ × ℝ → ℝ} (hb : b < 0)
    (hcontain : ∀ V ∈ Icc a b, B0.b0vOfV n V ∈ Icc (uIn/2) 0)
    (hmargin : ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧ r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d) :
    ∀ V ∈ Icc a b, d ≤ r (uIn,V) ∧ r (uIn,V) ≤ r (uIn,V0)-d := by
  intro V hV
  have hh := hmargin (B0.b0vOfV n V) (hcontain V hV)
  simpa only [B0.b0Vchart_b0vOfV hn (hV.2.trans_lt hb)] using hh

end CriticalCollapse.RiiEps
