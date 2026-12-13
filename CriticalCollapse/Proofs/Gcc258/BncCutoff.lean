module

public import CriticalCollapse.Proofs.Gcc258.BncExist

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 GtCt14 Bnc238

/--: the MG-APP cutoff is the largest threshold
at most one on whose open positive range the three stated admissibility
tests hold. `P` is their conjunction, left abstract because the numerical
upper bound is independent of those tests. The supremum formulation also
specifies the cutoff when only the set of admissible thresholds is given. -/
noncomputable def bncMassGapCutoff (P : ℝ → Prop) : ℝ :=
  sSup {d : ℝ | d ≤ 1 ∧ ∀ ε ∈ Ioo 0 d, P ε}

/--: the family cutoff is the minimum
of BN-01, the radial-margin threshold, the common Props 6.3–6.6 threshold,
and the MG-APP cutoff of -/
noncomputable def bncFamilyCutoff (ε₁ ε₂ εStar : ℝ) (P : ℝ → Prop) : ℝ :=
  min (min (min ε₁ ε₂) εStar) (bncMassGapCutoff P)

/-- Graph node BNC09-01S, cutoff preparation:
the MG cutoff is at most one by its own source definition. -/
theorem bnc0901S_massGapCutoff_le_one (P : ℝ → Prop) :
    bncMassGapCutoff P ≤ 1 := by
  apply csSup_le
  · exact ⟨0, by norm_num, fun ε hε => (not_lt_of_ge hε.1.le hε.2).elim⟩
  · exact fun _ h => h.1

/-- Graph node BNC09-01S, cutoff definition check: the supremum is itself admissible on its open positive range,
so this carrier realizes the source's largest threshold, not merely an
upper bound on admissible thresholds. -/
theorem bnc0901S_massGapCutoff_spec (P : ℝ → Prop) :
    (∀ ε ∈ Ioo 0 (bncMassGapCutoff P), P ε) ∧
      ∀ d : ℝ, d ≤ 1 → (∀ ε ∈ Ioo 0 d, P ε) → d ≤ bncMassGapCutoff P := by
  have hne : ({d : ℝ | d ≤ 1 ∧ ∀ ε ∈ Ioo 0 d, P ε}).Nonempty :=
    ⟨0, by norm_num, fun ε hε => (not_lt_of_ge hε.1.le hε.2).elim⟩
  have hb : BddAbove {d : ℝ | d ≤ 1 ∧ ∀ ε ∈ Ioo 0 d, P ε} :=
    ⟨1, fun _ h => h.1⟩
  constructor
  · intro ε hε
    obtain ⟨d,hd,hed⟩ := exists_lt_of_lt_csSup hne hε.2
    exact hd.2 ε ⟨hε.1,hed⟩
  · intro d hd hP
    exact le_csSup hb ⟨hd,hP⟩

/-- Graph node BNC09-01S, cutoff preparation: the family cutoff is at most one. No
normalization of any of the other three thresholds is needed. -/
theorem bnc0901S_familyCutoff_le_one (ε₁ ε₂ εStar : ℝ) (P : ℝ → Prop) :
    bncFamilyCutoff ε₁ ε₂ εStar P ≤ 1 :=
  (min_le_right _ _).trans (bnc0901S_massGapCutoff_le_one P)

/-- Graph node BNC09-01S, compact-family preparation: membership of the compact interval in the source family range
discharges the previously explicit epsilon_b <= 1 premise. -/
theorem bnc0901S_compact_upper {εa εb ε₁ ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff ε₁ ε₂ εStar P)) :
    0 < εa ∧ εb < 1 := by
  exact ⟨(hJ ⟨le_rfl,hab⟩).1,
    ((hJ ⟨hab,le_rfl⟩).2).trans_le (bnc0901S_familyCutoff_le_one _ _ _ _)⟩

/-- Graph node BNC09-01S, datum preparation:
the explicit source A2/A3 bounds follow on the actual family range, with
no extra smallness assumption on epsilon_b. -/
theorem bnc0901S_datumBounds {c εa εb ε uIn α s ε₁ ε₂ εStar : ℝ}
    {P : ℝ → Prop} (hc : 0 ≤ c) (hε : ε ∈ Icc εa εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff ε₁ ε₂ εStar P))
    (huIn : |uIn| < 1) (hs : 0 < s) (hα : uIn ≤ α)
    (hαs : α+s ≤ Elem.uEps ε/2) :
    ContDiffOn ℝ 3 (bncCentreDatum c ε) (Icc α (α+s)) ∧
      fC2Norm α s (bncCentreDatum c ε) ≤ bncA2 c εa ∧
      fC3Norm α s (bncCentreDatum c ε) ≤ bncA3 c εa := by
  have h := bnc0901S_compact_upper (hε.1.trans hε.2) hJ
  exact bnc0901S_datumBounds_smallParameters hc h.1 hε.1
    (hε.2.trans h.2.le) huIn hs hα hαs

end CriticalCollapse.Gcc258
