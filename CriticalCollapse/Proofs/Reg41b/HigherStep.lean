module

public import CriticalCollapse.Proofs.Reg41b.Sources
public import CriticalCollapse.Proofs.Reg41b.HigherTransport

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Induction data of S2, at a=k+2. The two V fields
carry the mixed-to-pure induction data needed by the scalar transport source. -/
def Reg41UState (R A S : Set (ℝ × ℝ)) (k : ℕ) (r l φ : ℝ × ℝ → ℝ) : Prop :=
  Reg41AlongGood R A S true (k + 1) φ ∧
  Reg41AlongGood R A S true (k + 1) l ∧
  Reg41AlongGood R A S true (k + 2) r ∧
  Reg41AlongGood R A S true k (partialV R φ) ∧
  Reg41AlongGood R A S true k (partialV R r)

/-- Graph node B0-REG41#S2-pure-u-derivatives:
order-zero extendability is a pure jet of order zero. -/
theorem reg41_alongGood_zero {R A S : Set (ℝ × ℝ)} {b : Bool} {f : ℝ × ℝ → ℝ}
    (hf : Reg41LocalExt A S f) : Reg41AlongGood R A S b 0 f := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact hf

/-- Graph node B0-REG41#S2-pure-u-derivatives:
one induction step extends the next scalar and lapse u derivatives by transport, and then
the next radius u derivative by Raychaudhuri. -/
theorem reg41_uState_step {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) (k : ℕ)
    (hs : Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) k r (fun p => Real.log (Ω2 p)) φ) :
    Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) (k + 1) r (fun p => Real.log (Ω2 p)) φ := by
  let R := toUV n '' regionII n Λ uIn
  let A := reg41Above n Λ uIn
  let S := reg41Strip n Λ uIn
  let l := fun p => Real.log (Ω2 p)
  have hd := reg41_localDomain (by omega) hΛ h
  obtain ⟨hrs, hps, hls⟩ := reg41_localSmooth_inputs (by omega) hΛ h
  obtain ⟨hp, hl, hr, hpv, hrv⟩ := hs
  have hp0 := hp 0 (by omega)
  have hl0 := hl 0 (by omega)
  have hr0 := hr 0 (by omega)
  have hpu := (reg41AlongGood_succ.1 hp).2
  have hru := (reg41AlongGood_succ.1 hr).2
  have hru0 := hru 0 (by omega)
  simp only [reg41Partial_true] at hpu hru hru0
  obtain ⟨heG, heHL, heHR, heRU⟩ := reg41_local_equations (by omega) hΛ h
  have hrpos : ∀ p ∈ A, 0 < r p := fun _ hp =>
    reg41_radius_pos_strict h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hrn : ∀ p ∈ A, r p ≠ 0 := fun p hp => (hrpos p hp).ne'
  obtain ⟨hri0, hsq0, hsi0⟩ := reg41_local_radius_algebra hn hΛ h
  have hri := reg41AlongGood_inv hd true k hrs hrn hri0
    (reg41AlongGood_mono (show k ≤ k + 2 by omega) hr)
  have hG := reg41AlongGood_G hd true k hrs hps hrn hri
    (reg41AlongGood_mono (Nat.le_succ k) hru) hrv hpu hpv
  have hpv' : Reg41AlongGood R A S true (k + 1) (partialV R φ) :=
    reg41AlongGood_succ.2 ⟨hpv 0 (by omega), by
      simp only [reg41Partial_true]
      exact reg41AlongGood_congr hd heG.symm hG⟩
  have hHR := reg41AlongGood_HR hd true k Λ hls hrs
    (reg41AlongGood_mono (Nat.le_succ k) hl)
    (reg41AlongGood_mono (show k ≤ k + 2 by omega) hr)
  have hrv' : Reg41AlongGood R A S true (k + 1) (partialV R r) :=
    reg41AlongGood_succ.2 ⟨hrv 0 (by omega), by
      simp only [reg41Partial_true]
      exact reg41AlongGood_congr hd heHR.symm hHR⟩
  have hsqS := reg41LocalSmooth_sqrt hrs hrn
  have hsiS := reg41LocalSmooth_inv hsqS (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne')
  have hsq := reg41AlongGood_sqrt hd true (k + 1) hrs hrpos hsq0 hsi0
    (reg41AlongGood_mono (Nat.le_succ (k + 1)) hr)
  have hsi := reg41AlongGood_inv hd true (k + 1) hsqS
    (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne') hsi0 hsq
  have hpuS := reg41LocalSmooth_partial hd true hps
  simp only [reg41Partial_true] at hpuS
  have hsource := reg41AlongGood_scalarSource hd true (k + 1) hrs hps hrpos hru hpv' hsi
  have hgS := reg41LocalSmooth_mul hsqS hpuS
  have hg := reg41_transportAlongGood (by omega) hΛ h hgS
    (reg41_local_weighted_equation (by omega) hΛ h) (k + 1) hsource
  have hpu' : Reg41AlongGood R A S true (k + 1) (partialU R φ) := by
    apply reg41AlongGood_congr hd (f := fun p => (Real.sqrt (r p))⁻¹ *
      (Real.sqrt (r p) * partialU R φ p)) _ (reg41AlongGood_mul hd true (k + 1) hsiS hgS hsi hg)
    intro p hp
    simp only [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hrpos p hp)).ne', one_mul]
  have hp' : Reg41AlongGood R A S true (k + 2) φ :=
    reg41AlongGood_succ.2 ⟨hp0, by simpa only [reg41Partial_true] using hpu'⟩
  have hHL := reg41AlongGood_HL hd true (k + 1) Λ hls hps hl hpu' hpv'
  have hluS := reg41LocalSmooth_partial hd true hls
  simp only [reg41Partial_true] at hluS
  have hlu' := reg41_transportAlongGood (by omega) hΛ h hluS heHL (k + 1) hHL
  have hl' : Reg41AlongGood R A S true (k + 2) l :=
    reg41AlongGood_succ.2 ⟨hl0, by simpa only [reg41Partial_true] using hlu'⟩
  have hRU := reg41AlongGood_RU hd true (k + 1) hrs hls hps
    (reg41AlongGood_mono (Nat.le_succ (k + 1)) hr) hru hlu' hpu'
  have hruu : Reg41AlongGood R A S true (k + 1) (partialU R (partialU R r)) :=
    reg41AlongGood_congr hd heRU.symm hRU
  have hru' : Reg41AlongGood R A S true (k + 2) (partialU R r) :=
    reg41AlongGood_succ.2 ⟨hru0, by simpa only [reg41Partial_true] using hruu⟩
  have hr' : Reg41AlongGood R A S true (k + 3) r :=
    reg41AlongGood_succ.2 ⟨hr0, by simpa only [reg41Partial_true] using hru'⟩
  exact ⟨hp', hl', hr', hpv', hrv'⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives:
the induction starts from the R0 order-zero/one extensions and second radius derivative. -/
theorem reg41_uState_zero {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) 0 r (fun p => Real.log (Ω2 p)) φ := by
  have loc := fun {f} (hf : Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn) f) =>
    reg41_localExt_of_ext (by omega) hΛ hf
  obtain ⟨l', _, φ', hlc, hle, _, _, _, hpc, hpe⟩ := b0Reg41R0_lapsePhi hn hΛ h
  obtain ⟨r', rv', hrc, hre, hrvc, hrve⟩ := b0Reg41R0_radius hn hΛ h
  have hp0 := loc ⟨φ', hpc, hpe⟩
  have hl0 := loc ⟨l', hlc, hle⟩
  have hr0 := loc ⟨r', hrc, hre⟩
  have hpu := loc (b0Reg41R0_scalarU hn hΛ h)
  have hlu := loc (b0Reg41R0_lapseU hn hΛ h)
  have hru := loc (b0Reg41R0_radiusU hn hΛ h)
  have hruu := loc (b0Reg41R0_radiusUU hn hΛ h)
  refine ⟨reg41AlongGood_succ.2 ⟨hp0, ?_⟩, reg41AlongGood_succ.2 ⟨hl0, ?_⟩,
    reg41AlongGood_succ.2 ⟨hr0, ?_⟩, ?_, ?_⟩
  · simpa only [reg41Partial_true] using reg41_alongGood_zero hpu
  · simpa only [reg41Partial_true] using reg41_alongGood_zero hlu
  · simp only [reg41Partial_true]
    exact reg41AlongGood_succ.2 ⟨hru, by
      simpa only [reg41Partial_true] using reg41_alongGood_zero hruu⟩
  · exact reg41_alongGood_zero (loc ((h.pureVExtensions 1 le_rfl (by norm_num)).1))
  · exact reg41_alongGood_zero (loc ⟨rv', hrvc, hrve⟩)

/-- Graph node B0-REG41#S2-pure-u-derivatives:
both induction steps hold unconditionally from the node inputs, supplying pure u jets
through order three for scalar/lapse and four for radius. -/
theorem b0Reg41S2_pureU_local {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) 2 r (fun p => Real.log (Ω2 p)) φ :=
  reg41_uState_step hn hΛ h 1 (reg41_uState_step hn hΛ h 0 (reg41_uState_zero hn hΛ h))

end CriticalCollapse.B0
