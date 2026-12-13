module

public import CriticalCollapse.Proofs.BnChainA.SourceLimit
public import CriticalCollapse.Proofs.Loc4Thm171.JetBounds

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4b Loc4Thm171

/-- Graph node BNC09-Rp-LOC#limit-c3, frozen-jet substitution
: agreement on the closed carrier suffices
to replace the approximants and their limit in every jet. -/
theorem bnc09RpLoc_jet_congr {D : Set (ℝ × ℝ)} {k : ℕ}
    {fn gn : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hl : UniformJetLimit k D fn f) (hn : ∀ n, EqOn (fn n) (gn n) D)
    (he : EqOn f g D) : UniformJetLimit k D gn g := by
  induction k generalizing fn gn f g with
  | zero => exact ((show TendstoUniformlyOn fn f atTop D from hl).congr
      (Eventually.of_forall hn)).congr_right he
  | succ k ih =>
    exact ⟨(hl.1.congr (Eventually.of_forall hn)).congr_right he,
      ih hl.2.1 (fun n p hp => Calc.partialU_congr (hn n) hp)
        (fun p hp => Calc.partialU_congr he hp),
      ih hl.2.2 (fun n p hp => Calc.partialV_congr (hn n) hp)
        (fun p hp => Calc.partialV_congr he hp)⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, sums of actual convergent
jets. -/
theorem bnc09RpLoc_jet_add {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {k : ℕ} {fn gn : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hgn : ∀ n, ContDiffOn ℝ k (gn n) D)
    (hf : ContDiffOn ℝ k f D) (hg : ContDiffOn ℝ k g D)
    (lf : UniformJetLimit k D fn f) (lg : UniformJetLimit k D gn g) :
    UniformJetLimit k D (fun n p => fn n p+gn n p) (fun p => f p+g p) := by
  induction k generalizing fn gn f g with
  | zero => exact lf.add lg
  | succ k ih =>
    refine ⟨lf.1.add lg.1,?_,?_⟩
    all_goals
      first
      | have hh := ih (fun n => Calc.contDiffOn_partialU hu (hfn n))
          (fun n => Calc.contDiffOn_partialU hu (hgn n))
          (Calc.contDiffOn_partialU hu hf) (Calc.contDiffOn_partialU hu hg) lf.2.1 lg.2.1
        exact bnc09RpLoc_jet_congr hh
          (fun n p hp => (DoubleNull.partialU_add (hu p hp)
            ((hfn n).differentiableOn (by norm_num) p hp)
            ((hgn n).differentiableOn (by norm_num) p hp)).symm)
          (fun p hp => (DoubleNull.partialU_add (hu p hp)
            (hf.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)).symm)
      | have hh := ih (fun n => Calc.contDiffOn_partialV hu (hfn n))
          (fun n => Calc.contDiffOn_partialV hu (hgn n))
          (Calc.contDiffOn_partialV hu hf) (Calc.contDiffOn_partialV hu hg) lf.2.2 lg.2.2
        exact bnc09RpLoc_jet_congr hh
          (fun n p hp => (DoubleNull.partialV_add (hu p hp)
            ((hfn n).differentiableOn (by norm_num) p hp)
            ((hgn n).differentiableOn (by norm_num) p hp)).symm)
          (fun p hp => (DoubleNull.partialV_add (hu p hp)
            (hf.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)).symm)

/-- Graph node BNC09-Rp-LOC#limit-c3, products of actual convergent
jets on the compact source carrier. -/
theorem bnc09RpLoc_jet_mul {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {k : ℕ} {fn gn : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hgn : ∀ n, ContDiffOn ℝ k (gn n) D)
    (hf : ContDiffOn ℝ k f D) (hg : ContDiffOn ℝ k g D)
    (lf : UniformJetLimit k D fn f) (lg : UniformJetLimit k D gn g) :
    UniformJetLimit k D (fun n p => fn n p*gn n p) (fun p => f p*g p) := by
  have values {an bn : ℕ → ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℝ}
      (han : ∀ n, ContinuousOn (an n) D) (hbn : ∀ n, ContinuousOn (bn n) D)
      (ha : ContinuousOn a D) (hb : ContinuousOn b D)
      (la : TendstoUniformlyOn an a atTop D) (lb : TendstoUniformlyOn bn b atTop D) :
      TendstoUniformlyOn (fun n p => an n p*bn n p) (fun p => a p*b p) atTop D := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp hc
    let lift (v : ℝ × ℝ → ℝ) (hv : ContinuousOn v D) : BoundedContinuousFunction D ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun p => v p,
        continuousOn_iff_continuous_domRestrict.mp hv⟩
    have a' : Tendsto (fun n => lift (an n) (han n)) atTop (𝓝 (lift a ha)) :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
        (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp la)
    have b' : Tendsto (fun n => lift (bn n) (hbn n)) atTop (𝓝 (lift b hb)) :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
        (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp lb)
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (a'.mul b'))
  induction k generalizing fn gn f g with
  | zero =>
    exact values (fun n => (hfn n).continuousOn) (fun n => (hgn n).continuousOn)
      hf.continuousOn hg.continuousOn lf lg
  | succ k ih =>
    refine ⟨values (fun n => (hfn n).continuousOn) (fun n => (hgn n).continuousOn)
      hf.continuousOn hg.continuousOn lf.1 lg.1,?_,?_⟩
    all_goals
      first
      | have hUn := fun n => Calc.contDiffOn_partialU hu (hfn n)
        have hVn := fun n => Calc.contDiffOn_partialU hu (hgn n)
        have hU := Calc.contDiffOn_partialU hu hf
        have hV := Calc.contDiffOn_partialU hu hg
        have lowf := uniformJetLimit_mono (Nat.le_succ k) lf
        have lowg := uniformJetLimit_mono (Nat.le_succ k) lg
        have lfreg (n : ℕ) : ContDiffOn ℝ k (fn n) D := (hfn n).of_le (by exact_mod_cast Nat.le_succ k)
        have lgreg (n : ℕ) : ContDiffOn ℝ k (gn n) D := (hgn n).of_le (by exact_mod_cast Nat.le_succ k)
        have lfr : ContDiffOn ℝ k f D := hf.of_le (by exact_mod_cast Nat.le_succ k)
        have lgr : ContDiffOn ℝ k g D := hg.of_le (by exact_mod_cast Nat.le_succ k)
        have hh := bnc09RpLoc_jet_add hu (fun n => (hUn n).mul (lgreg n))
          (fun n => (lfreg n).mul (hVn n)) (hU.mul lgr) (lfr.mul hV)
          (ih hUn lgreg hU lgr lf.2.1 lowg) (ih lfreg hVn lfr hV lowf lg.2.1)
        exact bnc09RpLoc_jet_congr hh
          (fun n p hp => (DoubleNull.partialU_mul (hu p hp)
            ((hfn n).differentiableOn (by norm_num) p hp)
            ((hgn n).differentiableOn (by norm_num) p hp)).symm)
          (fun p hp => (DoubleNull.partialU_mul (hu p hp)
            (hf.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)).symm)
      | have hUn := fun n => Calc.contDiffOn_partialV hu (hfn n)
        have hVn := fun n => Calc.contDiffOn_partialV hu (hgn n)
        have hU := Calc.contDiffOn_partialV hu hf
        have hV := Calc.contDiffOn_partialV hu hg
        have lowf := uniformJetLimit_mono (Nat.le_succ k) lf
        have lowg := uniformJetLimit_mono (Nat.le_succ k) lg
        have lfreg (n : ℕ) : ContDiffOn ℝ k (fn n) D := (hfn n).of_le (by exact_mod_cast Nat.le_succ k)
        have lgreg (n : ℕ) : ContDiffOn ℝ k (gn n) D := (hgn n).of_le (by exact_mod_cast Nat.le_succ k)
        have lfr : ContDiffOn ℝ k f D := hf.of_le (by exact_mod_cast Nat.le_succ k)
        have lgr : ContDiffOn ℝ k g D := hg.of_le (by exact_mod_cast Nat.le_succ k)
        have hh := bnc09RpLoc_jet_add hu (fun n => (hUn n).mul (lgreg n))
          (fun n => (lfreg n).mul (hVn n)) (hU.mul lgr) (lfr.mul hV)
          (ih hUn lgreg hU lgr lf.2.2 lowg) (ih lfreg hVn lfr hV lowf lg.2.2)
        exact bnc09RpLoc_jet_congr hh
          (fun n p hp => (DoubleNull.partialV_mul (hu p hp)
            ((hfn n).differentiableOn (by norm_num) p hp)
            ((hgn n).differentiableOn (by norm_num) p hp)).symm)
          (fun p hp => (DoubleNull.partialV_mul (hu p hp)
            (hf.differentiableOn (by norm_num) p hp) (hg.differentiableOn (by norm_num) p hp)).symm)

/-- Graph node BNC09-Rp-LOC#limit-c3, exponentiation of the actual
log-lapse jets. Compactness supplies the range
bound used for uniform continuity of the exponential. -/
theorem bnc09RpLoc_jet_exp {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {k : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hf : ContDiffOn ℝ k f D)
    (lf : UniformJetLimit k D fn f) :
    UniformJetLimit k D (fun n p => Real.exp (fn n p)) (fun p => Real.exp (f p)) := by
  have values {an : ℕ → ℝ × ℝ → ℝ} {a : ℝ × ℝ → ℝ}
      (ha : ContinuousOn a D) (la : TendstoUniformlyOn an a atTop D) :
      TendstoUniformlyOn (fun n p => Real.exp (an n p)) (fun p => Real.exp (a p)) atTop D := by
    obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn ha
    let K := |M|+1
    have hin : ∀ p ∈ D, a p ∈ Icc (-K) K := by
      intro p hp
      apply abs_le.mp
      have hh := hM p hp
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (by dsimp [K]; linarith [le_abs_self M])
    have hevent : ∀ᶠ n in atTop, ∀ p ∈ D, an n p ∈ Icc (-K) K := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp la 1 (by norm_num)] with n hn p hp
      apply abs_le.mp
      have he := hn p hp
      rw [Real.dist_eq,abs_sub_comm] at he
      have hh := hM p hp
      rw [Real.norm_eq_abs] at hh
      calc
        |an n p| ≤ |an n p-a p|+|a p| := by
          simpa using abs_add_le (an n p-a p) (a p)
        _ ≤ K := by dsimp [K]; linarith [le_abs_self M]
    exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hevent hin
      (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn) la
  have rule {a : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a D) (d : Bool) :
      EqOn (pd D d (fun p => Real.exp (a p)))
        (fun p => Real.exp (a p)*pd D d a p) D := by
    intro p hp
    have hh := ((ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.exp).fderivWithin (hu p hp)
    cases d <;> simp [pd,partialU,partialV,hh]
  induction k generalizing fn f with
  | zero => exact values hf.continuousOn lf
  | succ k ih =>
    have lowfn (n : ℕ) : ContDiffOn ℝ k (fn n) D :=
      (hfn n).of_le (by exact_mod_cast Nat.le_succ k)
    have lowf : ContDiffOn ℝ k f D := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have lexp := ih lowfn lowf (uniformJetLimit_mono (Nat.le_succ k) lf)
    have hn1 (n : ℕ) : ContDiffOn ℝ 1 (fn n) D := (hfn n).of_le (by norm_num)
    have h1 : ContDiffOn ℝ 1 f D := hf.of_le (by norm_num)
    refine ⟨values hf.continuousOn lf.1,?_,?_⟩
    · have hh := bnc09RpLoc_jet_mul hc hu (fun n => (lowfn n).exp)
        (fun n => Calc.contDiffOn_partialU hu (hfn n)) lowf.exp
        (Calc.contDiffOn_partialU hu hf) lexp lf.2.1
      exact bnc09RpLoc_jet_congr hh
        (fun n p hp => (rule (hn1 n) true hp).symm)
        (fun p hp => (rule h1 true hp).symm)
    · have hh := bnc09RpLoc_jet_mul hc hu (fun n => (lowfn n).exp)
        (fun n => Calc.contDiffOn_partialV hu (hfn n)) lowf.exp
        (Calc.contDiffOn_partialV hu hf) lexp lf.2.2
      exact bnc09RpLoc_jet_congr hh
        (fun n p hp => (rule (hn1 n) false hp).symm)
        (fun p hp => (rule h1 false hp).symm)

end CriticalCollapse.BnChainA
