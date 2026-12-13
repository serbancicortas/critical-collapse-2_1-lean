module

public import CriticalCollapse.Proofs.Reg41b.Context
public import CriticalCollapse.Proofs.Reg41b.AlongComm

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- The scalar mixed-derivative source G_phi. -/
noncomputable def reg41G (R : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -((2 : ℝ)⁻¹ * ((partialU R r p * partialV R φ p +
    partialV R r p * partialU R φ p) * (r p)⁻¹))

/-- The logarithmic lapse source H_l. -/
noncomputable def reg41HL (R : Set (ℝ × ℝ)) (Λ : ℝ) (l φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -(partialU R φ p * partialV R φ p) + Λ / 2 * Real.exp (l p)

/-- The radius wave source H_r. -/
noncomputable def reg41HR (Λ : ℝ) (l r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => Λ / 2 * (Real.exp (l p) * r p)

/-- The weighted scalar transport source. -/
noncomputable def reg41ScalarSource (R : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -((2 : ℝ)⁻¹ * ((partialU R r p * partialV R φ p) * (Real.sqrt (r p))⁻¹))

/-- The u Raychaudhuri source. -/
noncomputable def reg41RU (R : Set (ℝ × ℝ)) (r l φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => partialU R r p * partialU R l p - r p * (partialU R φ p * partialU R φ p)

/-- Graph node B0-REG41#S1-mixed-to-pure:
the three wave sources and u Raychaudhuri source equal their frozen within-domain derivatives. -/
theorem reg41_local_equations {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' regionII n Λ uIn
    let A := reg41Above n Λ uIn
    let l := fun p => Real.log (Ω2 p)
    EqOn (partialU R (partialV R φ)) (reg41G R r φ) A ∧
    EqOn (partialV R (partialU R l)) (reg41HL R Λ l φ) A ∧
    EqOn (partialU R (partialV R r)) (reg41HR Λ l r) A ∧
    EqOn (partialU R (partialU R r)) (reg41RU R r l φ) A := by
  let R := toUV n '' regionII n Λ uIn
  have hd := reg41_localDomain hn hΛ h
  obtain ⟨_, _, _, _, _, hpos, heqs⟩ := h.smoothSolution 2 le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have he := (heqs p (hd.subset hp)).1
    have hr0 : r p ≠ 0 := (reg41_radius_pos_strict h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).ne'
    dsimp [reg41G]
    field_simp
    linarith
  · intro p hp
    rw [reg41_lapse_VU hn hΛ h (hd.subset hp)]
    simp only [reg41HL, Real.exp_log (hpos p (hd.subset hp))]
  · intro p hp
    have he := (heqs p (hd.subset hp)).2.1
    simp only [reg41HR, Real.exp_log (hpos p (hd.subset hp))]
    linarith
  · intro p hp
    rw [reg41_radius_UU h (hd.subset hp)]
    simp only [reg41RU, pow_two]

/-- Graph node B0-REG41#S2-pure-u-derivatives:
the weighted scalar derivative has the asserted V derivative on the strict transport domain. -/
theorem reg41_local_weighted_equation {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' regionII n Λ uIn
    EqOn (partialV R (fun p => Real.sqrt (r p) * partialU R φ p))
      (reg41ScalarSource R r φ) (reg41Above n Λ uIn) := by
  let R := toUV n '' regionII n Λ uIn
  have hd := reg41_localDomain hn hΛ h
  obtain ⟨hrs, hps, _⟩ := reg41_localSmooth_inputs hn hΛ h
  have hrpos : ∀ p ∈ reg41Above n Λ uIn, 0 < r p :=
    fun _ hp => reg41_radius_pos_strict h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hss := reg41LocalSmooth_sqrt hrs (fun p hp => (hrpos p hp).ne')
  have hpu := reg41LocalSmooth_partial hd true hps
  dsimp only
  intro p hp
  have hh := reg41Local_partial_mul hd false hss hpu hp
  have hh' := reg41Local_partial_sqrt hd false hrs (fun p hp => (hrpos p hp).ne') hp
  simp only [reg41Partial_true, reg41Partial_false] at hh hh'
  rw [hh, hh']
  have he := ((h.smoothSolution 2 le_rfl).2.2.2.2.2.2 p (hd.subset hp)).1
  rw [← reg41Local_comm hd hps hp] at he
  have hs := Real.sq_sqrt (hrpos p hp).le
  have hsn : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.2 (hrpos p hp)).ne'
  dsimp [reg41ScalarSource]
  field_simp
  rw [hs]
  linarith

section JetAlgebra
variable {R A S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R A)
variable {r l φ : ℝ × ℝ → ℝ}

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for pure directional derivatives of the scalar wave source. -/
theorem reg41AlongGood_G (b : Bool) (m : ℕ)
    (hrs : Reg41LocalSmooth R A r) (hps : Reg41LocalSmooth R A φ)
    (hrn : ∀ p ∈ A, r p ≠ 0)
    (hri : Reg41AlongGood R A S b m (fun p => (r p)⁻¹))
    (hru : Reg41AlongGood R A S b m (partialU R r))
    (hrv : Reg41AlongGood R A S b m (partialV R r))
    (hpu : Reg41AlongGood R A S b m (partialU R φ))
    (hpv : Reg41AlongGood R A S b m (partialV R φ)) :
    Reg41AlongGood R A S b m (reg41G R r φ) := by
  have hruS := reg41LocalSmooth_partial hd true hrs
  have hrvS := reg41LocalSmooth_partial hd false hrs
  have hpuS := reg41LocalSmooth_partial hd true hps
  have hpvS := reg41LocalSmooth_partial hd false hps
  simp only [reg41Partial_true, reg41Partial_false] at hruS hrvS hpuS hpvS
  have hsumS := reg41LocalSmooth_add (reg41LocalSmooth_mul hruS hpvS) (reg41LocalSmooth_mul hrvS hpuS)
  have hsum := reg41AlongGood_add hd b m (reg41LocalSmooth_mul hruS hpvS)
    (reg41LocalSmooth_mul hrvS hpuS)
    (reg41AlongGood_mul hd b m hruS hpvS hru hpv)
    (reg41AlongGood_mul hd b m hrvS hpuS hrv hpu)
  have hprodS := reg41LocalSmooth_mul hsumS (reg41LocalSmooth_inv hrs hrn)
  have hprod := reg41AlongGood_mul hd b m hsumS (reg41LocalSmooth_inv hrs hrn) hsum hri
  have hcS : Reg41LocalSmooth R A (fun _ => (2 : ℝ)⁻¹) := fun _ _ _ => contDiffWithinAt_const
  exact reg41AlongGood_neg hd b m (reg41LocalSmooth_mul hcS hprodS)
    (reg41AlongGood_mul hd b m hcS hprodS (reg41AlongGood_const hd b m _) hprod)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for the lapse source. -/
theorem reg41AlongGood_HL (b : Bool) (m : ℕ) (Λ : ℝ)
    (hls : Reg41LocalSmooth R A l) (hps : Reg41LocalSmooth R A φ)
    (hl : Reg41AlongGood R A S b m l)
    (hpu : Reg41AlongGood R A S b m (partialU R φ))
    (hpv : Reg41AlongGood R A S b m (partialV R φ)) :
    Reg41AlongGood R A S b m (reg41HL R Λ l φ) := by
  have hpuS := reg41LocalSmooth_partial hd true hps
  have hpvS := reg41LocalSmooth_partial hd false hps
  simp only [reg41Partial_true, reg41Partial_false] at hpuS hpvS
  have hcS : Reg41LocalSmooth R A (fun _ => Λ / 2) := fun _ _ _ => contDiffWithinAt_const
  exact reg41AlongGood_add hd b m (reg41LocalSmooth_neg (reg41LocalSmooth_mul hpuS hpvS))
    (reg41LocalSmooth_mul hcS (reg41LocalSmooth_exp hls))
    (reg41AlongGood_neg hd b m (reg41LocalSmooth_mul hpuS hpvS)
      (reg41AlongGood_mul hd b m hpuS hpvS hpu hpv))
    (reg41AlongGood_mul hd b m hcS (reg41LocalSmooth_exp hls) (reg41AlongGood_const hd b m _)
      (reg41AlongGood_exp hd b m hls hl))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for the radius wave source. -/
theorem reg41AlongGood_HR (b : Bool) (m : ℕ) (Λ : ℝ)
    (hls : Reg41LocalSmooth R A l) (hrs : Reg41LocalSmooth R A r)
    (hl : Reg41AlongGood R A S b m l) (hr : Reg41AlongGood R A S b m r) :
    Reg41AlongGood R A S b m (reg41HR Λ l r) := by
  have hcS : Reg41LocalSmooth R A (fun _ => Λ / 2) := fun _ _ _ => contDiffWithinAt_const
  exact reg41AlongGood_mul hd b m hcS (reg41LocalSmooth_mul (reg41LocalSmooth_exp hls) hrs)
    (reg41AlongGood_const hd b m _)
    (reg41AlongGood_mul hd b m (reg41LocalSmooth_exp hls) hrs (reg41AlongGood_exp hd b m hls hl) hr)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives:
Leibniz algebra for the weighted scalar transport source. -/
theorem reg41AlongGood_scalarSource (b : Bool) (m : ℕ)
    (hrs : Reg41LocalSmooth R A r) (hps : Reg41LocalSmooth R A φ)
    (hrpos : ∀ p ∈ A, 0 < r p)
    (hru : Reg41AlongGood R A S b m (partialU R r))
    (hpv : Reg41AlongGood R A S b m (partialV R φ))
    (hsi : Reg41AlongGood R A S b m (fun p => (Real.sqrt (r p))⁻¹)) :
    Reg41AlongGood R A S b m (reg41ScalarSource R r φ) := by
  have hruS := reg41LocalSmooth_partial hd true hrs
  have hpvS := reg41LocalSmooth_partial hd false hps
  simp only [reg41Partial_true, reg41Partial_false] at hruS hpvS
  have hsiS := reg41LocalSmooth_inv (reg41LocalSmooth_sqrt hrs (fun p hp => (hrpos p hp).ne'))
    (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne')
  have hprodS := reg41LocalSmooth_mul (reg41LocalSmooth_mul hruS hpvS) hsiS
  have hprod := reg41AlongGood_mul hd b m (reg41LocalSmooth_mul hruS hpvS) hsiS
    (reg41AlongGood_mul hd b m hruS hpvS hru hpv) hsi
  have hcS : Reg41LocalSmooth R A (fun _ => (2 : ℝ)⁻¹) := fun _ _ _ => contDiffWithinAt_const
  exact reg41AlongGood_neg hd b m (reg41LocalSmooth_mul hcS hprodS)
    (reg41AlongGood_mul hd b m hcS hprodS (reg41AlongGood_const hd b m _) hprod)

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives:
Leibniz algebra for the u Raychaudhuri source. -/
theorem reg41AlongGood_RU (b : Bool) (m : ℕ)
    (hrs : Reg41LocalSmooth R A r) (hls : Reg41LocalSmooth R A l)
    (hps : Reg41LocalSmooth R A φ)
    (hr : Reg41AlongGood R A S b m r)
    (hru : Reg41AlongGood R A S b m (partialU R r))
    (hlu : Reg41AlongGood R A S b m (partialU R l))
    (hpu : Reg41AlongGood R A S b m (partialU R φ)) :
    Reg41AlongGood R A S b m (reg41RU R r l φ) := by
  have hruS := reg41LocalSmooth_partial hd true hrs
  have hluS := reg41LocalSmooth_partial hd true hls
  have hpuS := reg41LocalSmooth_partial hd true hps
  simp only [reg41Partial_true] at hruS hluS hpuS
  apply reg41AlongGood_congr hd (g := reg41RU R r l φ) (f := fun p =>
    partialU R r p * partialU R l p + -(r p * (partialU R φ p * partialU R φ p)))
    (fun _ _ => by simp only [reg41RU, sub_eq_add_neg])
  exact reg41AlongGood_add hd b m (reg41LocalSmooth_mul hruS hluS)
    (reg41LocalSmooth_neg (reg41LocalSmooth_mul hrs (reg41LocalSmooth_mul hpuS hpuS)))
    (reg41AlongGood_mul hd b m hruS hluS hru hlu)
    (reg41AlongGood_neg hd b m (reg41LocalSmooth_mul hrs (reg41LocalSmooth_mul hpuS hpuS))
      (reg41AlongGood_mul hd b m hrs (reg41LocalSmooth_mul hpuS hpuS) hr
        (reg41AlongGood_mul hd b m hpuS hpuS hpu hpu)))

end JetAlgebra

end CriticalCollapse.B0
