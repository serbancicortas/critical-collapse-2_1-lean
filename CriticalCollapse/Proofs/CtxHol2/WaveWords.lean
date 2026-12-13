module

public import CriticalCollapse.Proofs.CtxHol2.WordBounds
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b

/-- Graph node CTX-HOL: the mixed wave
equation together with the two pure bounds controls every second-order null
word, including its value on the boundary. -/
theorem ctxHol_wave_words_two {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (hint : Q ⊆ closure (interior Q)) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Q) (heq : EqOn (partialU Q (partialV Q f)) H Q)
    {B : ℝ} (hUU : ∀ p ∈ Q, |partialU Q (partialU Q f) p| ≤ B)
    (hVV : ∀ p ∈ Q, |partialV Q (partialV Q f) p| ≤ B)
    (hH : ∀ p ∈ Q, |H p| ≤ B) :
    ∀ d : Fin 2 → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B := by
  intro d p hp
  have huu := hUU p hp
  have hvv := hVV p hp
  have huv : |partialU Q (partialV Q f) p| ≤ B := by rw [heq hp]; exact hH p hp
  have hvu : |partialV Q (partialU Q f) p| ≤ B := by rw [Calc.partialV_partialU_comm hQ hint hf hp]; exact huv
  cases h0 : d 0 <;> cases h1 : d 1 <;> first
    | simpa [List.ofFn_succ,pd,h0,h1] using huu
    | simpa [List.ofFn_succ,pd,h0,h1] using hvv
    | simpa [List.ofFn_succ,pd,h0,h1] using huv
    | simpa [List.ofFn_succ,pd,h0,h1] using hvu

/-- Graph node CTX-HOL: every mixed third
radius word is a first derivative of the radius forcing. The two pure third
bounds and forcing-derivative bounds therefore control the full word family. -/
theorem ctxHol_wave_words_three {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (hint : Q ⊆ closure (interior Q)) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f Q) (heq : EqOn (partialU Q (partialV Q f)) H Q)
    {B : ℝ} (hUUU : ∀ p ∈ Q, |partialU Q (partialU Q (partialU Q f)) p| ≤ B)
    (hVVV : ∀ p ∈ Q, |partialV Q (partialV Q (partialV Q f)) p| ≤ B)
    (hHU : ∀ p ∈ Q, |partialU Q H p| ≤ B)
    (hHV : ∀ p ∈ Q, |partialV Q H p| ≤ B) :
    ∀ d : Fin 3 → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B := by
  have hf2 : ContDiffOn ℝ 2 f Q := hf.of_le (by norm_num)
  have hrev : EqOn (partialV Q (partialU Q f)) H Q := by
    intro p hp
    rw [Calc.partialV_partialU_comm hQ hint hf2 hp,heq hp]
  intro d p hp
  have huuu := hUUU p hp
  have hvvv := hVVV p hp
  have huuv : |partialU Q (partialU Q (partialV Q f)) p| ≤ B := by
    rw [DoubleNull.partialU_congr heq hp]; exact hHU p hp
  have huvu : |partialU Q (partialV Q (partialU Q f)) p| ≤ B := by
    rw [DoubleNull.partialU_congr hrev hp]; exact hHU p hp
  have hvuv : |partialV Q (partialU Q (partialV Q f)) p| ≤ B := by
    rw [DoubleNull.partialV_congr heq hp]; exact hHV p hp
  have hvvu : |partialV Q (partialV Q (partialU Q f)) p| ≤ B := by
    rw [DoubleNull.partialV_congr hrev hp]; exact hHV p hp
  have hvuu : |partialV Q (partialU Q (partialU Q f)) p| ≤ B := by
    rw [Calc.partialV_partialU_comm hQ hint (Calc.contDiffOn_partialU hQ (n := 2) hf) hp]
    exact huvu
  have huvv : |partialU Q (partialV Q (partialV Q f)) p| ≤ B := by
    rw [← Calc.partialV_partialU_comm hQ hint (Calc.contDiffOn_partialV hQ (n := 2) hf) hp]
    exact hvuv
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;> first
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using huuu
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using hvvv
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using huuv
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using huvu
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using hvuv
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using hvvu
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using hvuu
    | simpa [List.ofFn_succ,pd,h0,h1,h2] using huvv

/-- Graph node CTX-HOL: bounds for the three null
word families assemble into the actual source T_Q, with an absolute coordinate
factor 16. This is a quantitative conversion, independent of the fields. -/
theorem ctxHol_interiorTwoSup_of_null_words {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Q) (hω : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) Q)
    (hr : ContDiffOn ℝ 3 r Q) {B : ℝ} (hB : 0 ≤ B)
    (hbφ : ∀ d : Fin 2 → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) φ) p| ≤ B)
    (hbω : ∀ d : Fin 2 → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) p| ≤ B)
    (hbr : ∀ d : Fin 3 → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) r) p| ≤ B) :
    interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal (16*B) := by
  have hpφ := ctxHol_pullback_word_bound hQ 2 hφ hbφ
  have hpω := ctxHol_pullback_word_bound hQ 2 hω hbω
  have hpr := ctxHol_pullback_word_bound hQ 3 hr hbr
  apply iSup₂_le
  intro p hp
  have hsize (j : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ)
      (h : ∀ d : Fin j → Bool, |((List.ofFn d).foldr (fun b g => pd (rhoTDomain Q) b g) f) p| ≤ C) :
      pointDerivativeSize j (rhoTDomain Q) f p ≤ ENNReal.ofReal C :=
    iSup_le fun d => ENNReal.ofReal_le_ofReal (h d)
  have hh := add_le_add (add_le_add
    (hsize 2 (pullbackRhoT φ) (2^2*B) (fun d => hpφ d p hp))
    (hsize 2 (pullbackRhoT (fun p => Real.log (Ω2 p))) (2^2*B) (fun d => hpω d p hp)))
    (hsize 3 (pullbackRhoT r) (2^3*B) (fun d => hpr d p hp))
  convert hh using 1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end CriticalCollapse.CtxHol
