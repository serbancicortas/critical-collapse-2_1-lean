module

public import CriticalCollapse.Proofs.Reg41b.Geometry
public import CriticalCollapse.Proofs.Reg41.GoodV

@[expose] public section

namespace CriticalCollapse.B0

open Set Filter Topology

/-- Local calculus data for transport strictly above the curve
. The derivative domain stays the frozen within-domain R. -/
structure Reg41LocalDomain (R A : Set (ℝ × ℝ)) : Prop where
  subset : A ⊆ R
  near : ∀ p ∈ A, A ∈ 𝓝[R] p
  unique : UniqueDiffOn ℝ R
  interiorDense : R ⊆ closure (interior R)

/-- Smoothness near the transport points, with the original within-domain derivatives
. -/
def Reg41LocalSmooth (R A : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ p ∈ A, ContDiffWithinAt ℝ k f R p

/-- Continuous extension to S from the transport points A
. -/
def Reg41LocalExt (A S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F f A

/-- Pure coordinate words in a chosen direction. -/
noncomputable def reg41Along (R : Set (ℝ × ℝ)) (b : Bool) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, f => f
  | j + 1, f => reg41Partial b R (reg41Along R b j f)

/-- Extendability of all pure words through order m in one direction
. -/
def Reg41AlongGood (R A S : Set (ℝ × ℝ)) (b : Bool) (m : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ j ≤ m, Reg41LocalExt A S (reg41Along R b j f)

section
variable {R A S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R A)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): locally equal fields have equal partials. -/
theorem reg41Local_partial_congr (b : Bool) {f g : ℝ × ℝ → ℝ} (heq : EqOn f g A) :
    EqOn (reg41Partial b R f) (reg41Partial b R g) A := by
  intro p hp
  have hAe : ∀ᶠ q in 𝓝[R] p, q ∈ A := hd.near p hp
  have hh : f =ᶠ[𝓝[R] p] g := hAe.mono fun q hq => heq hq
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (reg41Dir b))
    (hh.fderivWithin_eq (heq hp))

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): coordinate differentiation preserves local smoothness. -/
theorem reg41LocalSmooth_partial (b : Bool) {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    Reg41LocalSmooth R A (reg41Partial b R f) := by
  intro k p hp
  exact ((hf (k + 1) p hp).fderivWithin_right hd.unique (by norm_cast) (hd.subset hp)).clm_apply
    contDiffWithinAt_const

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smooth functions are differentiable at transport points. -/
theorem reg41LocalSmooth_diff {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) {p : ℝ × ℝ}
    (hp : p ∈ A) : DifferentiableWithinAt ℝ f R p :=
  (hf 1 p hp).differentiableWithinAt one_ne_zero

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of a sum. -/
theorem reg41LocalSmooth_add {f g : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f)
    (hg : Reg41LocalSmooth R A g) : Reg41LocalSmooth R A (fun p => f p + g p) :=
  fun k p hp => (hf k p hp).add (hg k p hp)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of a product. -/
theorem reg41LocalSmooth_mul {f g : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f)
    (hg : Reg41LocalSmooth R A g) : Reg41LocalSmooth R A (fun p => f p * g p) :=
  fun k p hp => (hf k p hp).mul (hg k p hp)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of a negative. -/
theorem reg41LocalSmooth_neg {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    Reg41LocalSmooth R A (fun p => -f p) := fun k p hp => (hf k p hp).neg

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of a reciprocal. -/
theorem reg41LocalSmooth_inv {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f)
    (hn : ∀ p ∈ A, f p ≠ 0) : Reg41LocalSmooth R A (fun p => (f p)⁻¹) :=
  fun k p hp => (hf k p hp).inv (hn p hp)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of a square root. -/
theorem reg41LocalSmooth_sqrt {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f)
    (hn : ∀ p ∈ A, f p ≠ 0) : Reg41LocalSmooth R A (fun p => Real.sqrt (f p)) :=
  fun k p hp => (hf k p hp).sqrt (hn p hp)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local smoothness of an exponential. -/
theorem reg41LocalSmooth_exp {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    Reg41LocalSmooth R A (fun p => Real.exp (f p)) := fun k p hp => (hf k p hp).exp

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local derivative of a sum. -/
theorem reg41Local_partial_add (b : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : Reg41LocalSmooth R A f) (hg : Reg41LocalSmooth R A g) :
    EqOn (reg41Partial b R (fun p => f p + g p))
      (fun p => reg41Partial b R f p + reg41Partial b R g p) A := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_fun_add (hd.unique p (hd.subset hp)) (reg41LocalSmooth_diff hf hp)
    (reg41LocalSmooth_diff hg hp)]
  rfl

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local Leibniz rule. -/
theorem reg41Local_partial_mul (b : Bool) {f g : ℝ × ℝ → ℝ}
    (hf : Reg41LocalSmooth R A f) (hg : Reg41LocalSmooth R A g) :
    EqOn (reg41Partial b R (fun p => f p * g p))
      (fun p => f p * reg41Partial b R g p + g p * reg41Partial b R f p) A := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_fun_mul (hd.unique p (hd.subset hp)) (reg41LocalSmooth_diff hf hp)
    (reg41LocalSmooth_diff hg hp)]
  simp [smul_eq_mul]

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local derivative of a negative. -/
theorem reg41Local_partial_neg (b : Bool) {f : ℝ × ℝ → ℝ} :
    EqOn (reg41Partial b R (fun p => -f p)) (fun p => -reg41Partial b R f p) A := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_fun_neg (hd.unique p (hd.subset hp))]
  rfl

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local reciprocal derivative. -/
theorem reg41Local_partial_inv (b : Bool) {f : ℝ × ℝ → ℝ}
    (hf : Reg41LocalSmooth R A f) (hn : ∀ p ∈ A, f p ≠ 0) :
    EqOn (reg41Partial b R (fun p => (f p)⁻¹))
      (fun p => -((f p)⁻¹ * (f p)⁻¹ * reg41Partial b R f p)) A := by
  intro p hp
  have hh := (hasDerivAt_inv (hn p hp)).comp_hasFDerivWithinAt p
    (reg41LocalSmooth_diff hf hp).hasFDerivWithinAt
  have he := hh.fderivWithin (hd.unique p (hd.subset hp))
  change fderivWithin ℝ (fun p => (f p)⁻¹) R p = _ at he
  unfold reg41Partial
  rw [he]
  simp [smul_eq_mul, pow_two, mul_assoc]

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local square-root derivative. -/
theorem reg41Local_partial_sqrt (b : Bool) {f : ℝ × ℝ → ℝ}
    (hf : Reg41LocalSmooth R A f) (hn : ∀ p ∈ A, f p ≠ 0) :
    EqOn (reg41Partial b R (fun p => Real.sqrt (f p)))
      (fun p => (2 : ℝ)⁻¹ * (Real.sqrt (f p))⁻¹ * reg41Partial b R f p) A := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_sqrt (reg41LocalSmooth_diff hf hp) (hn p hp)
    (hd.unique p (hd.subset hp))]
  simp [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): local exponential derivative. -/
theorem reg41Local_partial_exp (b : Bool) {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    EqOn (reg41Partial b R (fun p => Real.exp (f p)))
      (fun p => Real.exp (f p) * reg41Partial b R f p) A := by
  intro p hp
  unfold reg41Partial
  rw [fderivWithin_exp (reg41LocalSmooth_diff hf hp) (hd.unique p (hd.subset hp))]
  rfl

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): re-association of pure words. -/
theorem reg41Along_succ (b : Bool) (j : ℕ) :
    ∀ f, reg41Along R b (j + 1) f = reg41Along R b j (reg41Partial b R f) := by
  induction j with
  | zero => intro f; rfl
  | succ j ih => intro f; change reg41Partial b R _ = reg41Partial b R _; rw [ih]

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): pure words respect local equality. -/
theorem reg41Along_congr (b : Bool) (j : ℕ) :
    ∀ {f g}, EqOn f g A → EqOn (reg41Along R b j f) (reg41Along R b j g) A := by
  induction j with
  | zero => intro f g h; exact h
  | succ j ih => intro f g h; exact reg41Local_partial_congr hd b (ih h)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): extension respects local equality. -/
theorem reg41LocalExt_congr {f g : ℝ × ℝ → ℝ} (heq : EqOn f g A)
    (hf : Reg41LocalExt A S f) : Reg41LocalExt A S g := by
  obtain ⟨F, hFc, hFe⟩ := hf
  exact ⟨F, hFc, fun p hp => (hFe hp).trans (heq hp)⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): extension of a sum. -/
theorem reg41LocalExt_add {f g : ℝ × ℝ → ℝ} (hf : Reg41LocalExt A S f)
    (hg : Reg41LocalExt A S g) : Reg41LocalExt A S (fun p => f p + g p) := by
  obtain ⟨F, hFc, hFe⟩ := hf
  obtain ⟨G, hGc, hGe⟩ := hg
  exact ⟨fun p => F p + G p, hFc.add hGc, fun p hp => by simp only [hFe hp, hGe hp]⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): extension of a product. -/
theorem reg41LocalExt_mul {f g : ℝ × ℝ → ℝ} (hf : Reg41LocalExt A S f)
    (hg : Reg41LocalExt A S g) : Reg41LocalExt A S (fun p => f p * g p) := by
  obtain ⟨F, hFc, hFe⟩ := hf
  obtain ⟨G, hGc, hGe⟩ := hg
  exact ⟨fun p => F p * G p, hFc.mul hGc, fun p hp => by simp only [hFe hp, hGe hp]⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): extension of a negative. -/
theorem reg41LocalExt_neg {f : ℝ × ℝ → ℝ} (hf : Reg41LocalExt A S f) :
    Reg41LocalExt A S (fun p => -f p) := by
  obtain ⟨F, hFc, hFe⟩ := hf
  exact ⟨fun p => -F p, hFc.neg, fun p hp => by simp only [hFe hp]⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): extension of an exponential. -/
theorem reg41LocalExt_exp {f : ℝ × ℝ → ℝ} (hf : Reg41LocalExt A S f) :
    Reg41LocalExt A S (fun p => Real.exp (f p)) := by
  obtain ⟨F, hFc, hFe⟩ := hf
  exact ⟨fun p => Real.exp (F p), Real.continuous_exp.comp_continuousOn hFc,
    fun p hp => by simp only [hFe hp]⟩

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): pure jets respect equality. -/
theorem reg41AlongGood_congr {b : Bool} {m : ℕ} {f g : ℝ × ℝ → ℝ} (heq : EqOn f g A)
    (hf : Reg41AlongGood R A S b m f) : Reg41AlongGood R A S b m g :=
  fun j hj => reg41LocalExt_congr (reg41Along_congr hd b j heq) (hf j hj)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): restriction of jet order. -/
theorem reg41AlongGood_mono {b : Bool} {m m' : ℕ} {f : ℝ × ℝ → ℝ} (hm : m' ≤ m)
    (hf : Reg41AlongGood R A S b m f) : Reg41AlongGood R A S b m' f :=
  fun j hj => hf j (hj.trans hm)

/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): successor decomposition of pure jets. -/
theorem reg41AlongGood_succ {b : Bool} {m : ℕ} {f : ℝ × ℝ → ℝ} :
    Reg41AlongGood R A S b (m + 1) f ↔
      Reg41LocalExt A S f ∧ Reg41AlongGood R A S b m (reg41Partial b R f) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun j hj => ?_⟩
    rw [← reg41Along_succ]
    exact h (j + 1) (by omega)
  · rintro ⟨h0, h⟩ j hj
    cases j with
    | zero => exact h0
    | succ j => rw [reg41Along_succ]; exact h j (by omega)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): constants have extendable pure jets. -/
theorem reg41AlongGood_const (b : Bool) (m : ℕ) (c : ℝ) :
    Reg41AlongGood R A S b m (fun _ => c) := by
  induction m generalizing c with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst j
    exact ⟨fun _ => c, continuousOn_const, fun _ _ => rfl⟩
  | succ m ih =>
    apply reg41AlongGood_succ.2
    refine ⟨⟨fun _ => c, continuousOn_const, fun _ _ => rfl⟩, ?_⟩
    apply reg41AlongGood_congr hd _ (ih 0)
    intro p hp
    simp [reg41Partial]

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): sums preserve extendable pure jets. -/
theorem reg41AlongGood_add (b : Bool) (m : ℕ) :
    ∀ {f g}, Reg41LocalSmooth R A f → Reg41LocalSmooth R A g →
      Reg41AlongGood R A S b m f → Reg41AlongGood R A S b m g →
      Reg41AlongGood R A S b m (fun p => f p + g p) := by
  induction m with
  | zero =>
    intro f g _ _ hf hg j hj
    have : j = 0 := by omega
    subst j
    exact reg41LocalExt_add (hf 0 (by omega)) (hg 0 (by omega))
  | succ m ih =>
    intro f g hfs hgs hf hg
    rw [reg41AlongGood_succ] at hf hg ⊢
    exact ⟨reg41LocalExt_add hf.1 hg.1, reg41AlongGood_congr hd
      (reg41Local_partial_add hd b hfs hgs).symm
      (ih (reg41LocalSmooth_partial hd b hfs) (reg41LocalSmooth_partial hd b hgs) hf.2 hg.2)⟩

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): negatives preserve extendable pure jets. -/
theorem reg41AlongGood_neg (b : Bool) (m : ℕ) :
    ∀ {f}, Reg41LocalSmooth R A f → Reg41AlongGood R A S b m f →
      Reg41AlongGood R A S b m (fun p => -f p) := by
  induction m with
  | zero =>
    intro f _ hf j hj
    have : j = 0 := by omega
    subst j
    exact reg41LocalExt_neg (hf 0 (by omega))
  | succ m ih =>
    intro f hfs hf
    rw [reg41AlongGood_succ] at hf ⊢
    exact ⟨reg41LocalExt_neg hf.1, reg41AlongGood_congr hd (reg41Local_partial_neg hd b).symm
      (ih (reg41LocalSmooth_partial hd b hfs) hf.2)⟩

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): Leibniz algebra of extendable pure jets. -/
theorem reg41AlongGood_mul (b : Bool) (m : ℕ) :
    ∀ {f g}, Reg41LocalSmooth R A f → Reg41LocalSmooth R A g →
      Reg41AlongGood R A S b m f → Reg41AlongGood R A S b m g →
      Reg41AlongGood R A S b m (fun p => f p * g p) := by
  induction m with
  | zero =>
    intro f g _ _ hf hg j hj
    have : j = 0 := by omega
    subst j
    exact reg41LocalExt_mul (hf 0 (by omega)) (hg 0 (by omega))
  | succ m ih =>
    intro f g hfs hgs hf hg
    have hf' := reg41AlongGood_mono (Nat.le_succ m) hf
    have hg' := reg41AlongGood_mono (Nat.le_succ m) hg
    rw [reg41AlongGood_succ] at hf hg ⊢
    have hDf := reg41LocalSmooth_partial hd b hfs
    have hDg := reg41LocalSmooth_partial hd b hgs
    refine ⟨reg41LocalExt_mul hf.1 hg.1, reg41AlongGood_congr hd
      (reg41Local_partial_mul hd b hfs hgs).symm ?_⟩
    exact reg41AlongGood_add hd b m (reg41LocalSmooth_mul hfs hDg) (reg41LocalSmooth_mul hgs hDf)
      (ih hfs hDg hf' hg.2) (ih hgs hDf hg' hf.2)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): reciprocal jets, with their order-zero extension. -/
theorem reg41AlongGood_inv (b : Bool) (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hfs : Reg41LocalSmooth R A f) (hn : ∀ p ∈ A, f p ≠ 0)
    (hi : Reg41LocalExt A S (fun p => (f p)⁻¹)) :
    Reg41AlongGood R A S b m f → Reg41AlongGood R A S b m (fun p => (f p)⁻¹) := by
  induction m with
  | zero =>
    intro _ j hj
    have : j = 0 := by omega
    subst j
    exact hi
  | succ m ih =>
    intro hf
    have hfi := ih (reg41AlongGood_mono (Nat.le_succ m) hf)
    have hDf := (reg41AlongGood_succ.1 hf).2
    have hsi := reg41LocalSmooth_inv hfs hn
    apply reg41AlongGood_succ.2
    refine ⟨hi, reg41AlongGood_congr hd (reg41Local_partial_inv hd b hfs hn).symm ?_⟩
    exact reg41AlongGood_neg hd b m
      (reg41LocalSmooth_mul (reg41LocalSmooth_mul hsi hsi) (reg41LocalSmooth_partial hd b hfs))
      (reg41AlongGood_mul hd b m (reg41LocalSmooth_mul hsi hsi) (reg41LocalSmooth_partial hd b hfs)
        (reg41AlongGood_mul hd b m hsi hsi hfi hfi) hDf)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): exponential jets. -/
theorem reg41AlongGood_exp (b : Bool) (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hfs : Reg41LocalSmooth R A f) :
    Reg41AlongGood R A S b m f → Reg41AlongGood R A S b m (fun p => Real.exp (f p)) := by
  induction m with
  | zero =>
    intro hf j hj
    have : j = 0 := by omega
    subst j
    exact reg41LocalExt_exp (hf 0 (by omega))
  | succ m ih =>
    intro hf
    have hfe := ih (reg41AlongGood_mono (Nat.le_succ m) hf)
    apply reg41AlongGood_succ.2
    refine ⟨reg41LocalExt_exp (hf 0 (by omega)), reg41AlongGood_congr hd
      (reg41Local_partial_exp hd b hfs).symm ?_⟩
    exact reg41AlongGood_mul hd b m (reg41LocalSmooth_exp hfs)
      (reg41LocalSmooth_partial hd b hfs) hfe (reg41AlongGood_succ.1 hf).2

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives (L.350): square-root jets for positive radius. -/
theorem reg41AlongGood_sqrt (b : Bool) (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hfs : Reg41LocalSmooth R A f) (hpos : ∀ p ∈ A, 0 < f p)
    (hs : Reg41LocalExt A S (fun p => Real.sqrt (f p)))
    (hi : Reg41LocalExt A S (fun p => (Real.sqrt (f p))⁻¹)) :
    Reg41AlongGood R A S b m f → Reg41AlongGood R A S b m (fun p => Real.sqrt (f p)) := by
  induction m with
  | zero =>
    intro _ j hj
    have : j = 0 := by omega
    subst j
    exact hs
  | succ m ih =>
    intro hf
    have hfsq := reg41LocalSmooth_sqrt hfs (fun p hp => (hpos p hp).ne')
    have hgs := ih (reg41AlongGood_mono (Nat.le_succ m) hf)
    have hgi := reg41AlongGood_inv hd b m hfsq
      (fun p hp => (Real.sqrt_pos.2 (hpos p hp)).ne') hi hgs
    apply reg41AlongGood_succ.2
    refine ⟨hs, reg41AlongGood_congr hd
      (reg41Local_partial_sqrt hd b hfs (fun p hp => (hpos p hp).ne')).symm ?_⟩
    have hsc : Reg41LocalSmooth R A (fun _ => (2 : ℝ)⁻¹) := fun _ _ _ => contDiffWithinAt_const
    have hsi := reg41LocalSmooth_inv hfsq (fun p hp => (Real.sqrt_pos.2 (hpos p hp)).ne')
    exact reg41AlongGood_mul hd b m (reg41LocalSmooth_mul hsc hsi) (reg41LocalSmooth_partial hd b hfs)
      (reg41AlongGood_mul hd b m hsc hsi (reg41AlongGood_const hd b m _) hgi)
      (reg41AlongGood_succ.1 hf).2

end

end CriticalCollapse.B0
