module

public import CriticalCollapse.Proofs.Reg41b.AlongComm

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- All coordinate jets through order m extend from A to S, recursively by the innermost
coordinate derivative. -/
def Reg41FullGood (R A S : Set (ℝ × ℝ)) : ℕ → (ℝ × ℝ → ℝ) → Prop
  | 0, f => Reg41LocalExt A S f
  | m + 1, f => Reg41LocalExt A S f ∧ ∀ b, Reg41FullGood R A S m (reg41Partial b R f)

section
variable {R A S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R A)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): all jets respect local equality. -/
theorem reg41FullGood_congr (m : ℕ) : ∀ {f g}, EqOn f g A →
    Reg41FullGood R A S m f → Reg41FullGood R A S m g := by
  induction m with
  | zero => intro f g he hf; exact reg41LocalExt_congr he hf
  | succ m ih =>
    intro f g he hf
    exact ⟨reg41LocalExt_congr he hf.1, fun b => ih (reg41Local_partial_congr hd b he) (hf.2 b)⟩

/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): every full jet has an order-zero extension. -/
theorem reg41FullGood_ext {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : Reg41FullGood R A S m f) :
    Reg41LocalExt A S f := by
  cases m with
  | zero => exact hf
  | succ m => exact hf.1

/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): lowering full jet order. -/
theorem reg41FullGood_mono {m m' : ℕ} {f : ℝ × ℝ → ℝ} (hm : m' ≤ m)
    (hf : Reg41FullGood R A S m f) : Reg41FullGood R A S m' f := by
  induction m generalizing m' f with
  | zero =>
    have : m' = 0 := by omega
    subst m'
    exact hf
  | succ m ih =>
    cases m' with
    | zero => exact hf.1
    | succ m' => exact ⟨hf.1, fun b => ih (by omega) (hf.2 b)⟩

/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): full jets contain all pure jets. -/
theorem reg41FullGood_along (b : Bool) (m : ℕ) : ∀ {f}, Reg41FullGood R A S m f →
    Reg41AlongGood R A S b m f := by
  induction m with
  | zero =>
    intro f hf j hj
    have : j = 0 := by omega
    subst j
    exact hf
  | succ m ih =>
    intro f hf
    exact reg41AlongGood_succ.2 ⟨hf.1, ih (hf.2 b)⟩

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): constants have full jets. -/
theorem reg41FullGood_const (m : ℕ) (c : ℝ) : Reg41FullGood R A S m (fun _ => c) := by
  induction m generalizing c with
  | zero => exact ⟨fun _ => c, continuousOn_const, fun _ _ => rfl⟩
  | succ m ih =>
    refine ⟨⟨fun _ => c, continuousOn_const, fun _ _ => rfl⟩, fun b => ?_⟩
    apply reg41FullGood_congr hd m _ (ih 0)
    intro p hp
    simp [reg41Partial]

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): sums preserve full jets. -/
theorem reg41FullGood_add (m : ℕ) : ∀ {f g}, Reg41LocalSmooth R A f → Reg41LocalSmooth R A g →
    Reg41FullGood R A S m f → Reg41FullGood R A S m g →
    Reg41FullGood R A S m (fun p => f p + g p) := by
  induction m with
  | zero => intro f g _ _ hf hg; exact reg41LocalExt_add hf hg
  | succ m ih =>
    intro f g hfs hgs hf hg
    refine ⟨reg41LocalExt_add hf.1 hg.1, fun b => ?_⟩
    exact reg41FullGood_congr hd m (reg41Local_partial_add hd b hfs hgs).symm
      (ih (reg41LocalSmooth_partial hd b hfs) (reg41LocalSmooth_partial hd b hgs) (hf.2 b) (hg.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): negatives preserve full jets. -/
theorem reg41FullGood_neg (m : ℕ) : ∀ {f}, Reg41LocalSmooth R A f → Reg41FullGood R A S m f →
    Reg41FullGood R A S m (fun p => -f p) := by
  induction m with
  | zero => intro f _ hf; exact reg41LocalExt_neg hf
  | succ m ih =>
    intro f hfs hf
    refine ⟨reg41LocalExt_neg hf.1, fun b => ?_⟩
    exact reg41FullGood_congr hd m (reg41Local_partial_neg hd b).symm
      (ih (reg41LocalSmooth_partial hd b hfs) (hf.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.329-342): Leibniz algebra for all coordinate words. -/
theorem reg41FullGood_mul (m : ℕ) : ∀ {f g}, Reg41LocalSmooth R A f → Reg41LocalSmooth R A g →
    Reg41FullGood R A S m f → Reg41FullGood R A S m g →
    Reg41FullGood R A S m (fun p => f p * g p) := by
  induction m with
  | zero => intro f g _ _ hf hg; exact reg41LocalExt_mul hf hg
  | succ m ih =>
    intro f g hfs hgs hf hg
    have hf' := reg41FullGood_mono (Nat.le_succ m) hf
    have hg' := reg41FullGood_mono (Nat.le_succ m) hg
    refine ⟨reg41LocalExt_mul hf.1 hg.1, fun b => ?_⟩
    have hDf := reg41LocalSmooth_partial hd b hfs
    have hDg := reg41LocalSmooth_partial hd b hgs
    exact reg41FullGood_congr hd m (reg41Local_partial_mul hd b hfs hgs).symm
      (reg41FullGood_add hd m (reg41LocalSmooth_mul hfs hDg) (reg41LocalSmooth_mul hgs hDf)
        (ih hfs hDg hf' (hg.2 b)) (ih hgs hDf hg' (hf.2 b)))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): full reciprocal jets. -/
theorem reg41FullGood_inv (m : ℕ) {f : ℝ × ℝ → ℝ} (hfs : Reg41LocalSmooth R A f)
    (hn : ∀ p ∈ A, f p ≠ 0) (hi : Reg41LocalExt A S (fun p => (f p)⁻¹)) :
    Reg41FullGood R A S m f → Reg41FullGood R A S m (fun p => (f p)⁻¹) := by
  induction m with
  | zero => intro _; exact hi
  | succ m ih =>
    intro hf
    have hfi := ih (reg41FullGood_mono (Nat.le_succ m) hf)
    have hsi := reg41LocalSmooth_inv hfs hn
    refine ⟨hi, fun b => reg41FullGood_congr hd m (reg41Local_partial_inv hd b hfs hn).symm ?_⟩
    exact reg41FullGood_neg hd m
      (reg41LocalSmooth_mul (reg41LocalSmooth_mul hsi hsi) (reg41LocalSmooth_partial hd b hfs))
      (reg41FullGood_mul hd m (reg41LocalSmooth_mul hsi hsi) (reg41LocalSmooth_partial hd b hfs)
        (reg41FullGood_mul hd m hsi hsi hfi hfi) (hf.2 b))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): full exponential jets. -/
theorem reg41FullGood_exp (m : ℕ) {f : ℝ × ℝ → ℝ} (hfs : Reg41LocalSmooth R A f) :
    Reg41FullGood R A S m f → Reg41FullGood R A S m (fun p => Real.exp (f p)) := by
  induction m with
  | zero => intro hf; exact reg41LocalExt_exp hf
  | succ m ih =>
    intro hf
    have hfe := ih (reg41FullGood_mono (Nat.le_succ m) hf)
    refine ⟨reg41LocalExt_exp hf.1, fun b => reg41FullGood_congr hd m
      (reg41Local_partial_exp hd b hfs).symm ?_⟩
    exact reg41FullGood_mul hd m (reg41LocalSmooth_exp hfs) (reg41LocalSmooth_partial hd b hfs)
      hfe (hf.2 b)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
pure jets through m+2 together with m full jets of the mixed source give all jets through m+2. -/
theorem reg41FullGood_of_pure (m : ℕ) : ∀ {f H : ℝ × ℝ → ℝ},
    Reg41LocalSmooth R A f →
    EqOn (reg41Partial true R (reg41Partial false R f)) H A →
    Reg41AlongGood R A S true (m + 2) f → Reg41AlongGood R A S false (m + 2) f →
    Reg41FullGood R A S m H → Reg41FullGood R A S (m + 2) f := by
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
      · exact reg41LocalExt_congr ((reg41Local_partial_comm hd false true hfs).trans he).symm hH
      · exact (reg41AlongGood_succ.1 (reg41AlongGood_succ.1 hu).2).2 0 (by omega)
  | succ m ih =>
    intro f H hfs he hu hv hH
    have hVU := (reg41Local_partial_comm hd false true hfs).trans he
    have hfu : Reg41AlongGood R A S true (m + 2) (reg41Partial true R f) :=
      (reg41AlongGood_succ.1 hu).2
    have hfv : Reg41AlongGood R A S false (m + 2) (reg41Partial false R f) :=
      (reg41AlongGood_succ.1 hv).2
    have hfuV : Reg41AlongGood R A S false (m + 2) (reg41Partial true R f) :=
      reg41AlongGood_succ.2 ⟨(reg41AlongGood_succ.1 hu).2 0 (by omega),
        reg41AlongGood_congr hd hVU.symm (reg41FullGood_along false (m + 1) hH)⟩
    have hfvU : Reg41AlongGood R A S true (m + 2) (reg41Partial false R f) :=
      reg41AlongGood_succ.2 ⟨(reg41AlongGood_succ.1 hv).2 0 (by omega),
        reg41AlongGood_congr hd he.symm (reg41FullGood_along true (m + 1) hH)⟩
    have heU : EqOn (reg41Partial true R (reg41Partial false R (reg41Partial true R f)))
        (reg41Partial true R H) A := reg41Local_partial_congr hd true hVU
    have heV : EqOn (reg41Partial true R (reg41Partial false R (reg41Partial false R f)))
        (reg41Partial false R H) A :=
      (reg41Local_partial_comm hd true false (reg41LocalSmooth_partial hd false hfs)).trans
        (reg41Local_partial_congr hd false he)
    refine ⟨hu 0 (by omega), fun b => ?_⟩
    cases b
    · exact ih (reg41LocalSmooth_partial hd false hfs) heV hfvU hfv (hH.2 false)
    · exact ih (reg41LocalSmooth_partial hd true hfs) heU hfu hfuV (hH.2 true)

end

end CriticalCollapse.B0
