module

public import CriticalCollapse.Proofs.ReadyD179.Lapse1

/-!
# C3X-H2 factor toolbox: congruence, triple products, exponential, words
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

theorem supNorm_congr {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g Ω) :
    supNorm Ω f = supNorm Ω g := by
  unfold supNorm
  exact iSup_congr fun x => iSup_congr fun hx => by rw [h hx]

theorem zNorm_congr {α : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g Ω) :
    zNorm α Ω f = zNorm α Ω g := by
  unfold zNorm
  rw [supNorm_congr h, C3Ab3Full.zSemi_congr h]

/-- `‖c f g‖_𝒵 ≤ |c| ‖f‖_𝒵 ‖g‖_𝒵` (C3X-Z2 with a constant factor). -/
theorem zNorm_mul3_le {α : ℝ} {Ω : Set (ℝ × ℝ)} (c : ℝ) (f g : ℝ × ℝ → ℝ)
    (hf : zNorm α Ω f < ⊤) (hg : zNorm α Ω g < ⊤) :
    zNorm α Ω (fun p => c * f p * g p) ≤
      ENNReal.ofReal |c| * (zNorm α Ω f * zNorm α Ω g) := by
  have hc : zNorm α Ω (fun _ : ℝ × ℝ => c) < ⊤ :=
    lt_of_le_of_lt (zNorm_const_le α Ω c) ENNReal.ofReal_lt_top
  have h1 := (zSemi_mul_le α Ω (fun _ => c) f hc hf).2
  have hcf : zNorm α Ω ((fun _ : ℝ × ℝ => c) * f) < ⊤ :=
    lt_of_le_of_lt h1 (ENNReal.mul_lt_top hc hf)
  have h2 := (zSemi_mul_le α Ω ((fun _ : ℝ × ℝ => c) * f) g hcf hg).2
  have h3 : zNorm α Ω (fun p => c * f p * g p) ≤
      zNorm α Ω ((fun _ : ℝ × ℝ => c) * f) * zNorm α Ω g := h2
  calc _ ≤ _ := h3
    _ ≤ (zNorm α Ω (fun _ : ℝ × ℝ => c) * zNorm α Ω f) * zNorm α Ω g := by gcongr
    _ ≤ (ENNReal.ofReal |c| * zNorm α Ω f) * zNorm α Ω g := by
        gcongr; exact zNorm_const_le α Ω c
    _ = _ := by ring

theorem partial_exp {D : Set (ℝ × ℝ)} {ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hw : DifferentiableWithinAt ℝ ω D p) :
    partialU D (fun q => Real.exp (ω q)) p = Real.exp (ω p) * partialU D ω p ∧
    partialV D (fun q => Real.exp (ω q)) p = Real.exp (ω p) * partialV D ω p := by
  have he : HasFDerivWithinAt (fun q => Real.exp (ω q))
      (Real.exp (ω p) • fderivWithin ℝ ω D p) D p := hw.hasFDerivWithinAt.exp
  constructor
  · rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt he hD]; simp [partialU]
  · rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt he hD]; simp [partialV]

/-- Words of length two. -/
theorem word_two (w : Fin 2 → Bool) : ∃ b₁ b₂ : Bool, List.ofFn w = [b₁, b₂] :=
  ⟨w 0, w 1, by simp [List.ofFn_succ]⟩

theorem zSemi_le_zTop {n : ℕ} {α : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (w : Fin n → Bool) :
    zSemi α Ω (flatWordDerivative Ω (List.ofFn w) f) ≤ zTop n α Ω f :=
  le_iSup (fun w : Fin n → Bool => zSemi α Ω (flatWordDerivative Ω (List.ofFn w) f)) w

theorem zSemi_vv_le_zTop {α : ℝ} {Ω : Set (ℝ × ℝ)} (f : ℝ × ℝ → ℝ) :
    zSemi α Ω (partialV Ω (partialV Ω f)) ≤ zTop 2 α Ω f := by
  have h : List.ofFn (fun _ : Fin 2 => false) = [false, false] := by simp [List.ofFn_succ]
  have := zSemi_le_zTop (f := f) (α := α) (Ω := Ω) (fun _ : Fin 2 => false)
  rw [h] at this
  exact this

theorem zSemi_uv_le_zTop {α : ℝ} {Ω : Set (ℝ × ℝ)} (f : ℝ × ℝ → ℝ) :
    zSemi α Ω (partialV Ω (partialU Ω f)) ≤ zTop 2 α Ω f := by
  have h : List.ofFn (fun i : Fin 2 => if i = 0 then true else false) = [true, false] := by
    simp [List.ofFn_succ]
  have := zSemi_le_zTop (f := f) (α := α) (Ω := Ω) (fun i : Fin 2 => if i = 0 then true else false)
  rw [h] at this
  exact this

end CriticalCollapse.ReadyD179
