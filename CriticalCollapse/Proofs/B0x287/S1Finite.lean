module

public import CriticalCollapse.Proofs.Reg41b.FullSources
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 DoubleNull

section
variable {R S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R R)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
finite regularity drops by one under a frozen coordinate partial. -/
theorem s1Partial_contDiff {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f R) (b : Bool) :
    ContDiffOn ℝ k (reg41Partial b R f) R := by
  exact (hf.fderivWithin hd.unique (by norm_cast)).clm_apply contDiffOn_const

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): finite C2 suffices
for commuting the two frozen coordinate derivatives. -/
theorem s1Partial_comm {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f R) (b c : Bool) :
    EqOn (reg41Partial b R (reg41Partial c R f))
      (reg41Partial c R (reg41Partial b R f)) R := by
  cases b <;> cases c
  · exact fun _ _ => rfl
  · intro p hp
    exact (partialU_partialV_comm hf hd.unique hp (hd.interiorDense hp)).symm
  · intro p hp
    exact partialU_partialV_comm hf hd.unique hp (hd.interiorDense hp)
  · exact fun _ _ => rfl

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): the finite C1 Leibniz rule. -/
theorem s1Partial_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R)
    (hg : ContDiffOn ℝ 1 g R) (b : Bool) :
    EqOn (reg41Partial b R (fun p => f p * g p))
      (fun p => f p * reg41Partial b R g p + g p * reg41Partial b R f p) R := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_fun_mul (hd.unique p hp)
    (hf.differentiableOn one_ne_zero p hp) (hg.differentiableOn one_ne_zero p hp)]
  simp only [add_apply, smul_apply, smul_eq_mul]

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite C1 sum rule. -/
theorem s1Partial_add {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R)
    (hg : ContDiffOn ℝ 1 g R) (b : Bool) :
    EqOn (reg41Partial b R (fun p => f p + g p))
      (fun p => reg41Partial b R f p + reg41Partial b R g p) R := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_fun_add (hd.unique p hp)
    (hf.differentiableOn one_ne_zero p hp) (hg.differentiableOn one_ne_zero p hp)]
  rfl

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite jet sums. -/
theorem s1FullGood_add (m : ℕ) : ∀ {f g : ℝ × ℝ → ℝ},
    ContDiffOn ℝ m f R → ContDiffOn ℝ m g R →
    Reg41FullGood R R S m f → Reg41FullGood R R S m g →
    Reg41FullGood R R S m (fun p => f p + g p) := by
  induction m with
  | zero => intro f g _ _ hf hg; exact reg41LocalExt_add hf hg
  | succ m ih =>
    intro f g hfs hgs hf hg
    refine ⟨reg41LocalExt_add hf.1 hg.1, fun b => ?_⟩
    exact reg41FullGood_congr hd m (s1Partial_add hd
      (hfs.of_le (by norm_cast; omega)) (hgs.of_le (by norm_cast; omega)) b).symm
      (ih (s1Partial_contDiff hd hfs b) (s1Partial_contDiff hd hgs b) (hf.2 b) (hg.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite jet negatives. -/
theorem s1FullGood_neg (m : ℕ) : ∀ {f : ℝ × ℝ → ℝ},
    ContDiffOn ℝ m f R → Reg41FullGood R R S m f →
    Reg41FullGood R R S m (fun p => -f p) := by
  induction m with
  | zero => intro f _ hf; exact reg41LocalExt_neg hf
  | succ m ih =>
    intro f hfs hf
    refine ⟨reg41LocalExt_neg hf.1, fun b => ?_⟩
    have he : EqOn (reg41Partial b R (fun p => -f p))
        (fun p => -reg41Partial b R f p) R := by
      intro p hp
      unfold reg41Partial
      rw [fderivWithin_fun_neg (hd.unique p hp)]
      rfl
    exact reg41FullGood_congr hd m he.symm (ih (s1Partial_contDiff hd hfs b) (hf.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite jet products. -/
theorem s1FullGood_mul (m : ℕ) : ∀ {f g : ℝ × ℝ → ℝ},
    ContDiffOn ℝ m f R → ContDiffOn ℝ m g R →
    Reg41FullGood R R S m f → Reg41FullGood R R S m g →
    Reg41FullGood R R S m (fun p => f p * g p) := by
  induction m with
  | zero => intro f g _ _ hf hg; exact reg41LocalExt_mul hf hg
  | succ m ih =>
    intro f g hfs hgs hf hg
    have hf' := reg41FullGood_mono (Nat.le_succ m) hf
    have hg' := reg41FullGood_mono (Nat.le_succ m) hg
    have hfl : ContDiffOn ℝ m f R := hfs.of_le (by norm_cast; omega)
    have hgl : ContDiffOn ℝ m g R := hgs.of_le (by norm_cast; omega)
    have hDf := s1Partial_contDiff hd hfs
    have hDg := s1Partial_contDiff hd hgs
    refine ⟨reg41LocalExt_mul hf.1 hg.1, fun b => ?_⟩
    exact reg41FullGood_congr hd m (s1Partial_mul hd
      (hfs.of_le (by norm_cast; omega)) (hgs.of_le (by norm_cast; omega)) b).symm
      (s1FullGood_add hd m (hfl.mul (hDg b)) (hgl.mul (hDf b))
        (ih hfl (hDg b) hf' (hg.2 b)) (ih hgl (hDf b) hg' (hf.2 b)))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite reciprocal jets
use exactly nonvanishing on R and continuous extendability of the reciprocal. -/
theorem s1FullGood_inv (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hn : ∀ p ∈ R, f p ≠ 0) (hi : Reg41LocalExt R S (fun p => (f p)⁻¹)) :
    ContDiffOn ℝ m f R → Reg41FullGood R R S m f →
    Reg41FullGood R R S m (fun p => (f p)⁻¹) := by
  induction m with
  | zero => intro _ _; exact hi
  | succ m ih =>
    intro hfs hf
    have hfl : ContDiffOn ℝ m f R := hfs.of_le (by norm_cast; omega)
    have hfi := ih hfl (reg41FullGood_mono (Nat.le_succ m) hf)
    have hsi : ContDiffOn ℝ m (fun p => (f p)⁻¹) R := hfl.inv hn
    refine ⟨hi, fun b => ?_⟩
    have he : EqOn (reg41Partial b R (fun p => (f p)⁻¹))
        (fun p => -((f p)⁻¹ * (f p)⁻¹ * reg41Partial b R f p)) R := by
      intro p hp
      have hh := (hasDerivAt_inv (hn p hp)).comp_hasFDerivWithinAt p
        (hfs.differentiableOn (by simp) p hp).hasFDerivWithinAt
      have he := hh.fderivWithin (hd.unique p hp)
      change fderivWithin ℝ (fun p => (f p)⁻¹) R p = _ at he
      unfold reg41Partial
      rw [he]
      simp [smul_eq_mul, pow_two, mul_assoc]
    exact reg41FullGood_congr hd m he.symm
      (s1FullGood_neg hd m ((hsi.mul hsi).mul (s1Partial_contDiff hd hfs b))
        (s1FullGood_mul hd m (hsi.mul hsi) (s1Partial_contDiff hd hfs b)
          (s1FullGood_mul hd m hsi hsi hfi hfi) (hf.2 b)))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite exponential jets. -/
theorem s1FullGood_exp (m : ℕ) {f : ℝ × ℝ → ℝ} :
    ContDiffOn ℝ m f R → Reg41FullGood R R S m f →
    Reg41FullGood R R S m (fun p => Real.exp (f p)) := by
  induction m with
  | zero => intro _ hf; exact reg41LocalExt_exp hf
  | succ m ih =>
    intro hfs hf
    have hfl : ContDiffOn ℝ m f R := hfs.of_le (by norm_cast; omega)
    have hfe := ih hfl (reg41FullGood_mono (Nat.le_succ m) hf)
    refine ⟨reg41LocalExt_exp hf.1, fun b => ?_⟩
    have he : EqOn (reg41Partial b R (fun p => Real.exp (f p)))
        (fun p => Real.exp (f p) * reg41Partial b R f p) R := by
      intro p hp
      unfold reg41Partial
      rw [fderivWithin_exp (hfs.differentiableOn (by simp) p hp)
        (hd.unique p hp)]
      rfl
    exact reg41FullGood_congr hd m he.symm
      (s1FullGood_mul hd m hfl.exp (s1Partial_contDiff hd hfs b) hfe (hf.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure: pure
jets through m+2 and mixed-source jets through m suffice under only C^(m+2). -/
theorem s1FullGood_of_pure (m : ℕ) : ∀ {f H : ℝ × ℝ → ℝ},
    ContDiffOn ℝ (m + 2 : ℕ) f R →
    EqOn (reg41Partial true R (reg41Partial false R f)) H R →
    Reg41AlongGood R R S true (m + 2) f → Reg41AlongGood R R S false (m + 2) f →
    Reg41FullGood R R S m H → Reg41FullGood R R S (m + 2) f := by
  induction m with
  | zero =>
    intro f H hfs he hu hv hH
    refine ⟨hu 0 (by omega), fun b => ?_⟩
    cases b
    · refine ⟨(reg41AlongGood_succ.1 hv).2 0 (by omega), fun c => ?_⟩
      cases c
      · exact (reg41AlongGood_succ.1 (reg41AlongGood_succ.1 hv).2).2 0 (by omega)
      · exact reg41LocalExt_congr he.symm hH
    · refine ⟨(reg41AlongGood_succ.1 hu).2 0 (by omega), fun c => ?_⟩
      cases c
      · exact reg41LocalExt_congr ((s1Partial_comm hd hfs false true).trans he).symm hH
      · exact (reg41AlongGood_succ.1 (reg41AlongGood_succ.1 hu).2).2 0 (by omega)
  | succ m ih =>
    intro f H hfs he hu hv hH
    have hVU := (s1Partial_comm hd (hfs.of_le (by norm_cast; omega)) false true).trans he
    have hfu : Reg41AlongGood R R S true (m + 2) (reg41Partial true R f) :=
      (reg41AlongGood_succ.1 hu).2
    have hfv : Reg41AlongGood R R S false (m + 2) (reg41Partial false R f) :=
      (reg41AlongGood_succ.1 hv).2
    have hfuV : Reg41AlongGood R R S false (m + 2) (reg41Partial true R f) :=
      reg41AlongGood_succ.2 ⟨(reg41AlongGood_succ.1 hu).2 0 (by omega),
        reg41AlongGood_congr hd hVU.symm (reg41FullGood_along false (m + 1) hH)⟩
    have hfvU : Reg41AlongGood R R S true (m + 2) (reg41Partial false R f) :=
      reg41AlongGood_succ.2 ⟨(reg41AlongGood_succ.1 hv).2 0 (by omega),
        reg41AlongGood_congr hd he.symm (reg41FullGood_along true (m + 1) hH)⟩
    have heU : EqOn (reg41Partial true R (reg41Partial false R (reg41Partial true R f)))
        (reg41Partial true R H) R := reg41Local_partial_congr hd true hVU
    have heV : EqOn (reg41Partial true R (reg41Partial false R (reg41Partial false R f)))
        (reg41Partial false R H) R :=
      (s1Partial_comm hd (s1Partial_contDiff hd (k := 2) (hfs.of_le (by norm_cast; omega)) false) true false).trans
        (reg41Local_partial_congr hd false he)
    refine ⟨hu 0 (by omega), fun b => ?_⟩
    cases b
    · exact ih (s1Partial_contDiff hd (k := m + 2) (hfs.of_le (by norm_cast)) false) heV hfvU hfv (hH.2 false)
    · exact ih (s1Partial_contDiff hd (k := m + 2) (hfs.of_le (by norm_cast)) true) heU hfu hfuV (hH.2 true)

end

end CriticalCollapse.B0x287
