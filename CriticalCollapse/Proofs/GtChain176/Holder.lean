module

public import CriticalCollapse.Proofs.GtChain176.HolderUniform
public import CriticalCollapse.Proofs.GtChain176.Regularity

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass

/-- Graph node C3-HOL: a positive-radius classical
C² solution with tangential C³/C⁴ edge data is C³ on the whole closed
rectangle; its third scalar jets are Hölder at the scalar edge exponent,
and its third log lapse and fourth radius jets are Hölder at the minimum
edge exponent. The full top-order Hölder norms have a common bound
affine in the source edge Hölder norms. The source C³-sup form of constant
scope is certified by c3Hol_holder_uniform; no C³ bound is a premise here. -/
theorem c3Hol {Λ r₀ u₀ u₁ v₀ v₁ α β : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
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
    (∀ w : List Bool, w.length=3 →
      holderSemi α (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w φ) < ⊤) ∧
    (∀ w : List Bool, w.length=3 →
      holderSemi (min α β) (Icc u₀ u₁ ×ˢ Icc v₀ v₁)
        (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w (fun q => Real.log (Ω q))) < ⊤) ∧
    (∀ w : List Bool, w.length=4 →
      holderSemi (min α β) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w r) < ⊤) ∧
    ∃ C > 0,
      (∀ w : List Bool, w.length=3 →
        supNorm (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w φ)+
        holderSemi α (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w φ) ≤
        ENNReal.ofReal C*(1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ)) ∧
      (∀ w : List Bool, w.length=3 →
        supNorm (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w (fun q => Real.log (Ω q)))+
        holderSemi (min α β) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w (fun q => Real.log (Ω q))) ≤
        ENNReal.ofReal C*(1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ+
          edgeHolder 3 β u₀ u₁ v₀ v₁ (fun q => Real.log (Ω q))+edgeHolder 4 β u₀ u₁ v₀ v₁ r)) ∧
      (∀ w : List Bool, w.length=4 →
        supNorm (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w r)+
        holderSemi (min α β) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w r) ≤
        ENNReal.ofReal C*(1+edgeHolder 3 α u₀ u₁ v₀ v₁ φ+
          edgeHolder 3 β u₀ u₁ v₀ v₁ (fun q => Real.log (Ω q))+edgeHolder 4 β u₀ u₁ v₀ v₁ r)) := by
  have hs3 := c3Hol_regularity hu hv hr₀ hs hr hB hL hrB hrL
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun q => Real.log (Ω q)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs3.2.2.2.1
  have cp := hs3.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := hs3.2.2.1.log (fun p hp => (hs3.2.2.2.2.2.1 p hp).ne')
  have hcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Kr,hKr,br⟩ := c3Hol_compact_jet_bound hcomp hs3.2.1 4 cr
  obtain ⟨Kp,hKp,bp⟩ := c3Hol_compact_jet_bound hcomp hs3.2.1 3 cp
  obtain ⟨Kw,hKw,bw⟩ := c3Hol_compact_jet_bound hcomp hs3.2.1 3 cw
  obtain ⟨Ko,hKo,bo⟩ := c3Hol_compact_jet_bound hcomp hs3.2.1 0 (hs3.2.2.1.of_le (by norm_num))
  let K := 1+Kr+Kp+Kw+Ko+|Λ|
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg Λ]
  have hK : 0 ≤ K := by linarith
  have hKrK : Kr ≤ K := by dsimp [K]; linarith [abs_nonneg Λ]
  have hKpK : Kp ≤ K := by dsimp [K]; linarith [abs_nonneg Λ]
  have hKwK : Kw ≤ K := by dsimp [K]; linarith [abs_nonneg Λ]
  have hKoK : Ko ≤ K := by dsimp [K]; linarith [abs_nonneg Λ]
  have hΛK : |Λ| ≤ K := by dsimp [K]; linarith
  let ell := max 1 (max (u₁-u₀) (v₁-v₀))
  have hell : 1 ≤ ell := le_max_left _ _
  have huLen : u₁-u₀ ≤ ell := (le_max_left _ _).trans (le_max_right _ _)
  have hvLen : v₁-v₀ ≤ ell := (le_max_right _ _).trans (le_max_right _ _)
  let Ep := (edgeHolder 3 α u₀ u₁ v₀ v₁ φ).toReal
  let Eg := (edgeHolder 3 β u₀ u₁ v₀ v₁ ω+edgeHolder 4 β u₀ u₁ v₀ v₁ r).toReal
  have hEp0 : 0 ≤ Ep := ENNReal.toReal_nonneg
  have hEg0 : 0 ≤ Eg := ENNReal.toReal_nonneg
  have hEgfin : edgeHolder 3 β u₀ u₁ v₀ v₁ ω+edgeHolder 4 β u₀ u₁ v₀ v₁ r ≠ ⊤ := by
    exact ne_of_lt (ENNReal.add_lt_top.mpr ⟨hEw,hEr⟩)
  have eEp : edgeHolder 3 α u₀ u₁ v₀ v₁ φ ≤ ENNReal.ofReal Ep := by
    dsimp only [Ep]
    rw [ENNReal.ofReal_toReal hEp.ne]
  have eEg : edgeHolder 3 β u₀ u₁ v₀ v₁ ω+edgeHolder 4 β u₀ u₁ v₀ v₁ r ≤ ENNReal.ofReal Eg := by
    dsimp only [Eg]
    rw [ENNReal.ofReal_toReal hEgfin]
  obtain ⟨H,hH,huniform⟩ := c3Hol_holder_uniform r₀ K ell hr₀ hK1 hell
  have hHolder := huniform Λ u₀ u₁ v₀ v₁ α β Ep Eg hu hv huLen hvLen hα0 hα1 hβ0 hβ1 hEp0 hEg0 hΛK
    Ω r φ hs3 (br.mono hKrK) (bp.mono hKpK) (bw.mono hKwK) hr
    (fun p hp => (le_abs_self _).trans ((by simpa only [sub_zero] using bo.zero p hp : |Ω p| ≤ Ko).trans hKoK)) eEp eEg
  have hNorm {f : ℝ × ℝ → ℝ} {γ E : ℝ}
      (hE : 0 ≤ E) (b : ∀ p ∈ Q, |f p| ≤ K)
      (h : holderSemi γ Q f ≤ ENNReal.ofReal (H*(1+E))) :
      supNorm Q f+holderSemi γ Q f ≤ ENNReal.ofReal (K+H)*(1+ENNReal.ofReal E) := by
    calc _ ≤ ENNReal.ofReal K+ENNReal.ofReal (H*(1+E)) := add_le_add (supNorm_le_ofReal b) h
         _ = ENNReal.ofReal (K+H*(1+E)) := (ENNReal.ofReal_add hK (by positivity)).symm
         _ ≤ ENNReal.ofReal ((K+H)*(1+E)) := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hK hE])
         _ = _ := by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by norm_num) hE,ENNReal.ofReal_one]
  refine ⟨hs3,?_,?_,?_,K+H,by positivity,?_,?_,?_⟩
  · intro w hw
    exact (hHolder.1 w hw).trans_lt ENNReal.ofReal_lt_top
  · intro w hw
    exact (hHolder.2.1 w hw).trans_lt ENNReal.ofReal_lt_top
  · intro w hw
    exact (hHolder.2.2 w hw).trans_lt ENNReal.ofReal_lt_top
  · intro w hw
    have hh := hNorm hEp0 (gt22_words_of_jetDist w (bp.mono hKpK) (by omega)) (hHolder.1 w hw)
    simpa only [Ep,ENNReal.ofReal_toReal hEp.ne] using hh
  · intro w hw
    have hh := hNorm (add_nonneg hEp0 hEg0) (gt22_words_of_jetDist w (bw.mono hKwK) (by omega))
      (by simpa only [add_assoc] using hHolder.2.1 w hw)
    simpa only [ENNReal.ofReal_add hEp0 hEg0,Ep,Eg,ENNReal.ofReal_toReal hEp.ne,
      ENNReal.ofReal_toReal hEgfin,add_assoc] using hh
  · intro w hw
    have hh := hNorm (add_nonneg hEp0 hEg0) (gt22_words_of_jetDist w (br.mono hKrK) (by omega))
      (by simpa only [add_assoc] using hHolder.2.2 w hw)
    simpa only [ENNReal.ofReal_add hEp0 hEg0,Ep,Eg,ENNReal.ofReal_toReal hEp.ne,
      ENNReal.ofReal_toReal hEgfin,add_assoc] using hh

end CriticalCollapse.GtChain176
