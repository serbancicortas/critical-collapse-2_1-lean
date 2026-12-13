module

public import CriticalCollapse.Proofs.GtChain176.Holder
public import CriticalCollapse.Proofs.CtxHol2.HolderWords

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass CentreExt

/-- Graph node C3-HOL: the word carrier agrees with
the finite fold used by the source-coordinate conversion lemmas. -/
theorem c3Hol_foldr_word (Q : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    w.foldr (fun b g => pd Q b g) f = wordPartial Q w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change pd Q b (w.foldr (fun b g => pd Q b g) f) = wordPartial Q (b::w) f
    rw [ih]
    cases b <;> rfl

/-- Graph node C3-HOL (L.71–77): all null-word
Hölder estimates give the literal (rho,t) top-order Hölder size. The
conversion constant depends only on the derivative order. -/
theorem c3Hol_null_to_rhoT {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (j : ℕ) {f : ℝ × ℝ → ℝ} {B γ : ℝ} (cf : ContDiffOn ℝ j f Q)
    (hB : 0 ≤ B) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hb : ∀ w : List Bool, w.length=j → holderSemi γ Q (wordPartial Q w f) ≤ ENNReal.ofReal B) :
    c3xHolderDerivativeSize j γ (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal (2^(j+1)*B) := by
  apply ctxHol_holderSize_of_null_pairs hQ j cf hB hγ0 hγ1
  intro d p hp q hq
  simp only [c3Hol_foldr_word]
  exact ctxHol_pair_of_holder_bound hB (hb (List.ofFn d) (by simp)) p hp q hq

/-- Graph node C3-HOL: source-coordinate corollary
of the full theorem. It bounds the sum of the literal (rho,t) third scalar,
third log lapse, and fourth radius Hölder sizes by the source edge norm. -/
theorem c3Hol_rhoT {Λ r₀ u₀ u₁ v₀ v₁ α β : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hr₀ : 0 < r₀)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hs : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, r₀ ≤ r p)
    (hB : ContDiffOn ℝ 3 (fun u => (r (u,v₀),Real.log (Ω (u,v₀)),φ (u,v₀))) (Icc u₀ u₁))
    (hL : ContDiffOn ℝ 3 (fun v => (r (u₀,v),Real.log (Ω (u₀,v)),φ (u₀,v))) (Icc v₀ v₁))
    (hrB : ContDiffOn ℝ 4 (fun u => r (u,v₀)) (Icc u₀ u₁))
    (hrL : ContDiffOn ℝ 4 (fun v => r (u₀,v)) (Icc v₀ v₁))
    (hEp : edgeHolder 3 α u₀ u₁ v₀ v₁ φ < ⊤)
    (hEw : edgeHolder 3 β u₀ u₁ v₀ v₁ (fun q => Real.log (Ω q)) < ⊤)
    (hEr : edgeHolder 4 β u₀ u₁ v₀ v₁ r < ⊤) :
    IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ ∧
    ∃ C > 0,
      c3xHolderDerivativeSize 3 α (rhoTDomain (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 3 (min α β) (rhoTDomain (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) (pullbackRhoT (fun q => Real.log (Ω q)))+
      c3xHolderDerivativeSize 4 (min α β) (rhoTDomain (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) (pullbackRhoT r) ≤
      ENNReal.ofReal C*(1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ+
        edgeHolder 3 β u₀ u₁ v₀ v₁ (fun q => Real.log (Ω q))+edgeHolder 4 β u₀ u₁ v₀ v₁ r) := by
  obtain ⟨h3,_,_,_,C,hC,hP,hW,hR⟩ := c3Hol hu hv hr₀ hα0 hα1 hβ0 hβ1 hs hr hB hL hrB hrL hEp hEw hEr
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun q => Real.log (Ω q)
  let E := 1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ+edgeHolder 3 β u₀ u₁ v₀ v₁ ω+edgeHolder 4 β u₀ u₁ v₀ v₁ r
  have hEfin : E ≠ ⊤ := by
    apply ne_of_lt
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,hEp⟩,hEw⟩,hEr⟩
  have hB0 : 0 ≤ C*E.toReal := mul_nonneg hC.le ENNReal.toReal_nonneg
  have hCE : ENNReal.ofReal C*E = ENNReal.ofReal (C*E.toReal) := by
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal hEfin]
  have hp : ∀ w : List Bool, w.length=3 → holderSemi α Q (wordPartial Q w φ) ≤ ENNReal.ofReal (C*E.toReal) := by
    intro w hw
    have he : 1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ ≤ E := by dsimp [E]; exact (le_add_of_nonneg_right (zero_le)).trans (le_add_of_nonneg_right (zero_le))
    exact ((le_add_of_nonneg_left (zero_le)).trans (hP w hw)).trans
      (hCE ▸ mul_le_mul_of_nonneg_left he (zero_le))
  have hw : ∀ w : List Bool, w.length=3 → holderSemi (min α β) Q (wordPartial Q w ω) ≤ ENNReal.ofReal (C*E.toReal) := by
    intro w hw
    rw [← hCE]
    exact (le_add_of_nonneg_left (zero_le)).trans (hW w hw)
  have hr : ∀ w : List Bool, w.length=4 → holderSemi (min α β) Q (wordPartial Q w r) ≤ ENNReal.ofReal (C*E.toReal) := by
    intro w hw
    rw [← hCE]
    exact (le_add_of_nonneg_left (zero_le)).trans (hR w hw)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using h3.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := h3.2.2.1.log (fun p hp => (h3.2.2.2.2.2.1 p hp).ne')
  have hγ0 : 0 ≤ min α β := le_min hα0 hβ0
  have hγ1 : min α β ≤ 1 := (min_le_left α β).trans hα1
  have p := c3Hol_null_to_rhoT h3.2.1 3 h3.2.2.2.2.1 hB0 hα0 hα1 hp
  have w := c3Hol_null_to_rhoT h3.2.1 3 cw hB0 hγ0 hγ1 hw
  have r := c3Hol_null_to_rhoT h3.2.1 4 cr hB0 hγ0 hγ1 hr
  refine ⟨h3,64*C,by positivity,?_⟩
  calc _ ≤ ENNReal.ofReal (2^(3+1)*(C*E.toReal))+ENNReal.ofReal (2^(3+1)*(C*E.toReal))+
          ENNReal.ofReal (2^(4+1)*(C*E.toReal)) := add_le_add (add_le_add p w) r
       _ = ENNReal.ofReal ((64*C)*E.toReal) := by
         rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
         congr 1
         norm_num
         ring
       _ = _ := by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hEfin]

end CriticalCollapse.GtChain176
