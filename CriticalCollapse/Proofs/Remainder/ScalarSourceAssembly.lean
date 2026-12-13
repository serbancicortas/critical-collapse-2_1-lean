module

public import CriticalCollapse.Proofs.Remainder.ExteriorSecondScalar
public import CriticalCollapse.Proofs.Remainder.ExteriorC1Radius
public import CriticalCollapse.Proofs.Remainder.ScalarNormalize

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXTE-CLOSE §§3.1,5.1: the mixed radius size follows from the
actual radius wave equation, with its exact beta weight. -/
theorem radius_mixed_source_size {x β S Λ O r z : ℝ}
    (hx : 0 < x) (hS : 0 ≤ S) (hO : |O| ≤ S*x^(β-1))
    (hr : |r| ≤ S*x) (he : 2*z = Λ*O*r) :
    |z| ≤ (|Λ| *S^2/2)*x^β := by
  have hp := weighted_mul hx hS hS hO (show |r| ≤ S*x^(1:ℝ) by simpa using hr)
  rw [show β-1+1 = β by ring] at hp
  have hh := congrArg abs he
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_mul] at hh
  have h := mul_le_mul_of_nonneg_left hp (abs_nonneg Λ)
  rw [abs_mul] at h
  nlinarith only [hh,h]

/-- EXT-D2, EXTE-CLOSE §5.1: remove all normalized-source premises
from the scalar transport. Only the physical size rows, first-order
radius/lapse/scalar differences and the already derived second radius
row are supplied. The mixed radius difference is derived internally
from the two frozen PDEs, and the background second scalar jet is shared. -/
theorem extD2_scalar_from_physical_estimates {S D B E Λ : ℝ}
    (hS : 0 < S) (hD : 0 ≤ D) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ K > 0, ∀ a b W β α η ε : ℝ,
      a < b → b < 0 → W ∈ Ioc (0:ℝ) 1 → -1 ≤ a → 0 ≤ β → α ≤ 2 →
      0 ≤ η → 0 ≤ 2*β-1/2-η → ε ∈ Icc (0:ℝ) 1 → |b|^η ≤ E*ε →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ →
      IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE →
      let Q := Icc a b ×ˢ Icc 0 W
      (∀ p ∈ Q,
        S⁻¹*|p.1| ≤ r p ∧ |r p| ≤ S*|p.1| ∧
        S⁻¹*|p.1| ≤ rE p ∧ |rE p| ≤ S*|p.1| ∧
        |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
        |partialV Q r p| ≤ S*|p.1|^(β+1) ∧ |partialV Q rE p| ≤ S*|p.1|^(β+1) ∧
        |partialV Q (partialV Q r) p| ≤ S*|p.1|^(2*β+1) ∧
        |partialV Q (partialV Q rE) p| ≤ S*|p.1|^(2*β+1) ∧
        |partialV Q φ p| ≤ S*|p.1|^β ∧ |partialV Q φE p| ≤ S*|p.1|^β ∧
        |partialV Q (partialV Q φ) p| ≤ S*|p.1|^(2*β) ∧
        |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ S*|p.1|^(-1:ℝ) ∧
        |Ω p| ≤ S*|p.1|^(β-1) ∧ |ΩE p| ≤ S*|p.1|^(β-1)) →
      (∀ p ∈ Q,
        |rE p-r p| ≤ D*ε*|p.1|^(β+1-η) ∧
        |partialU Q rE p-partialU Q r p| ≤ D*ε*(|p.1|^(2-η)+p.2*|p.1|^(β-η)) ∧
        |partialV Q rE p-partialV Q r p| ≤ D*ε*|p.1|^(β+1-η) ∧
        |partialV Q (partialV Q rE) p-partialV Q (partialV Q r) p| ≤ D*ε*|p.1|^(2*β+1-η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ D*ε*|p.1|^(β-η) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ D*ε*|p.1|^(1-α-η) ∧
        |ΩE p-Ω p| ≤ D*ε*|p.1|^(β-1-η)) →
      (∀ V ∈ Icc 0 W,
        |partialV Q (partialV Q φE) (b,V)-(1-ε)*partialV Q (partialV Q φ) (b,V)| ≤ B*|b|^(2*β)) →
      ∀ p ∈ Q,
        |partialV Q (partialV Q φE) p-(1-ε)*partialV Q (partialV Q φ) p| ≤ K*ε*|p.1|^(2*β-η) := by
  let CN := 1+S+|Λ| *S^2/2
  let DN := 1+D+|Λ| *S*(D+D)/2
  have hCN : 0 < CN := by dsimp [CN]; positivity
  have hSC : S ≤ CN := by
    have hh : 0 ≤ |Λ| *S^2/2 := by positivity
    dsimp [CN]
    linarith
  have hLC : |Λ| *S^2/2 ≤ CN := by dsimp [CN]; linarith
  have hDN : 0 ≤ DN := by dsimp [DN]; positivity
  have hDD : D ≤ DN := by
    have hh : 0 ≤ |Λ| *S*(D+D)/2 := by positivity
    dsimp [DN]
    linarith
  have hLD : |Λ| *S*(D+D)/2 ≤ DN := by dsimp [DN]; linarith
  obtain ⟨K,hK,HK⟩ := extD2_scalar_from_normalized_estimates
    hCN (by positivity : 0 ≤ 2*DN+CN) hB hE
  refine ⟨K,hK,?_⟩
  intro a b W β α η ε hab hb hW ha hβ hα hη hβη hε hsmall Ω r φ ΩE rE φE hs he
    Q hsize hdiff hedge
  let s : ℝ × ℝ → Fin 8 → ℝ := fun p =>
    ![|p.1|,1,|p.1| *|p.1|^β,|p.1|^β,|p.1| *(|p.1|^β)^2,|p.1|^β,(|p.1|^β)^2,1/|p.1|]
  let y : ℝ × ℝ → Fin 8 → ℝ := fun p =>
    ![r p,partialU Q r p,partialV Q r p,partialU Q (partialV Q r) p,
      partialV Q (partialV Q r) p,partialV Q φ p,partialV Q (partialV Q φ) p,partialU Q φ p]
  let yE : ℝ × ℝ → Fin 8 → ℝ := fun p =>
    ![rE p,partialU Q rE p,partialV Q rE p,partialU Q (partialV Q rE) p,
      partialV Q (partialV Q rE) p,partialV Q φE p,partialV Q (partialV Q φ) p,partialU Q φE p]
  have hx (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hscale (p : ℝ × ℝ) (hp : p ∈ Q) :
      s p = ![|p.1|,1,|p.1|^(β+1),|p.1|^β,|p.1|^(2*β+1),|p.1|^β,|p.1|^(2*β),|p.1|^(-1:ℝ)] := by
    have hpow : (|p.1|^β)^2 = |p.1|^(2*β) := by
      rw [mul_comm (2:ℝ) β,Real.rpow_mul (hx p hp).le,Real.rpow_two]
    funext i
    fin_cases i <;> dsimp [s]
    · rw [Real.rpow_add (hx p hp),Real.rpow_one,mul_comm]
    · rw [hpow,Real.rpow_add (hx p hp),Real.rpow_one,mul_comm]
    · exact hpow
    · rw [Real.rpow_neg_one,one_div]
  have hsp (p : ℝ × ℝ) (hp : p ∈ Q) (i : Fin 8) : 0 < s p i := by
    have := hx p hp
    fin_cases i <;> dsimp [s] <;> positivity
  have hraw (p : ℝ × ℝ) (hp : p ∈ Q) :
      (∀ i, |y p i| ≤ CN*s p i) ∧ (∀ i, |yE p i| ≤ CN*s p i) := by
    obtain ⟨hrl,hr,hrEl,hrE,hru,hruE,hrv,hrvE,hrvv,hrvvE,hfv,hfvE,hfvv,hfu,hfuE,hΩ,hΩE⟩ := hsize p hp
    have hm := radius_mixed_source_size (hx p hp) hS.le hΩ hr
      ((hs.2.2.2.2.2.2 p hp).2.1)
    have hmE := radius_mixed_source_size (hx p hp) hS.le hΩE hrE
      ((he.2.2.2.2.2.2 p hp).2.1)
    have widen {z A t : ℝ} (hAC : A ≤ CN) (hh : |z| ≤ A*t) (ht : 0 ≤ t) : |z| ≤ CN*t :=
      hh.trans (mul_le_mul_of_nonneg_right hAC ht)
    rw [hscale p hp]
    constructor
    · intro i
      fin_cases i <;> dsimp [y]
      · exact widen hSC hr (by positivity)
      · simpa using widen hSC (show |partialU Q r p| ≤ S*1 by simpa using hru) (by norm_num)
      · exact widen hSC hrv (by positivity)
      · exact widen hLC hm (by positivity)
      · exact widen hSC hrvv (by positivity)
      · exact widen hSC hfv (by positivity)
      · exact widen hSC hfvv (by positivity)
      · exact widen hSC hfu (by positivity)
    · intro i
      fin_cases i <;> dsimp [yE]
      · exact widen hSC hrE (by positivity)
      · simpa using widen hSC (show |partialU Q rE p| ≤ S*1 by simpa using hruE) (by norm_num)
      · exact widen hSC hrvE (by positivity)
      · exact widen hLC hmE (by positivity)
      · exact widen hSC hrvvE (by positivity)
      · exact widen hSC hfvE (by positivity)
      · exact widen hSC hfvv (by positivity)
      · exact widen hSC hfuE (by positivity)
  have hnorm (p : ℝ × ℝ) (hp : p ∈ Q) :
      (∀ i, |y p i/s p i| ≤ CN) ∧ (∀ i, |yE p i/s p i| ≤ CN) ∧
      CN⁻¹ ≤ y p 0/s p 0 ∧ CN⁻¹ ≤ yE p 0/s p 0 := by
    have hd (Y : Fin 8 → ℝ) (hh : ∀ i, |Y i| ≤ CN*s p i) (i : Fin 8) : |Y i/s p i| ≤ CN := by
      rw [abs_div,abs_of_pos (hsp p hp i)]
      exact (div_le_iff₀ (hsp p hp i)).mpr (hh i)
    refine ⟨hd (y p) (hraw p hp).1,hd (yE p) (hraw p hp).2,?_,?_⟩
    · change CN⁻¹ ≤ r p/|p.1|
      exact (le_div_iff₀ (hx p hp)).mpr
        ((mul_le_mul_of_nonneg_right ((inv_le_inv₀ hCN hS).mpr hSC) (abs_nonneg _)).trans (hsize p hp).1)
    · change CN⁻¹ ≤ rE p/|p.1|
      exact (le_div_iff₀ (hx p hp)).mpr
        ((mul_le_mul_of_nonneg_right ((inv_le_inv₀ hCN hS).mpr hSC) (abs_nonneg _)).trans (hsize p hp).2.2.1)
  refine HK a b W Λ β η ε hab hb hW.1 ha hη hβη hε hsmall Ω r φ ΩE rE φE hs he
    (fun p hp => hnorm p hp) ?_ hedge
  · intro p hp i
    let x := |p.1|
    let w := ε*x^(-η)
    have hx0 := hx p hp
    have hx1 : x ≤ 1 := by dsimp [x]; rw [abs_of_neg (hp.1.2.trans_lt hb)]; linarith only [ha,hp.1.1]
    have hew : ε ≤ w := by
      have hh := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show -η ≤ (0:ℝ) by linarith)
      simpa only [Real.rpow_zero,mul_one] using mul_le_mul_of_nonneg_left hh hε.1
    have cvt {z A t : ℝ} (hh : |z| ≤ A*ε*x^(t-η)) : |z| ≤ A*w*x^t := by
      apply hh.trans_eq
      change A*ε*x^(t-η) = A*w*x^t
      have hh : x^(t-η) = x^(-η)*x^t := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      rw [hh]
      dsimp only [w]
      ring
    have widen {z A t : ℝ} (hAD : A ≤ DN) (hh : |z| ≤ A*w*x^t) : |z| ≤ DN*w*x^t :=
      hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAD (hε.1.trans hew)) (by positivity))
    obtain ⟨hR,hRu,hRv,hRvv,hFv,hFu,hL⟩ := hdiff p hp
    have hm := exterior_radius_wave_weight (q := β-1) (η := η) (ε := ε) (Λ := Λ)
      (O := ΩE p) (R := rE p-r p) (r := r p) (L := ΩE p-Ω p)
      (d := partialU Q (partialV Q rE) p-partialU Q (partialV Q r) p)
      hx0 hx1 (show 0 ≤ β-1+1 by linarith) hε.1 hS.le hD hD
      (hsize p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by convert hR using 1 <;> congr 1 <;> ring) (hsize p hp).2.1
      (by convert hL using 1 <;> congr 1 <;> ring)
      (by linear_combination (he.2.2.2.2.2.2 p hp).2.1-(hs.2.2.2.2.2.2 p hp).2.1)
    have hrawDiff :
        |yE p 0-y p 0| ≤ DN*w*x^(β+1) ∧
        |yE p 1-y p 1| ≤ DN*w*(x^2+p.2*x^β) ∧
        |yE p 2-y p 2| ≤ DN*w*x^(β+1) ∧
        |yE p 3-y p 3| ≤ DN*w*x^β ∧
        |yE p 4-y p 4| ≤ DN*w*x^(2*β+1) ∧
        |yE p 5-(1-ε)*y p 5| ≤ DN*w*x^β ∧ yE p 6 = y p 6 ∧
        |yE p 7-(1-ε)*y p 7| ≤ DN*w*x^(1-α) := by
      refine ⟨widen hDD (cvt hR),?_,widen hDD (cvt hRv),?_,widen hDD (cvt hRvv),
        widen hDD (cvt hFv),rfl,widen hDD (cvt hFu)⟩
      · have eqt (t : ℝ) : ε*x^(t-η) = w*x^t := by
          have hh : x^(t-η) = x^(-η)*x^t := by
            rw [← Real.rpow_add hx0]
            congr 1
            ring
          rw [hh]
          dsimp only [w]
          ring
        have hh : |yE p 1-y p 1| ≤ D*w*(x^2+p.2*x^β) := by
          apply hRu.trans_eq
          change D*ε*(x^(2-η)+p.2*x^(β-η)) = D*w*(x^2+p.2*x^β)
          calc
            _ = D*(ε*x^(2-η)+p.2*(ε*x^(β-η))) := by ring
            _ = _ := by rw [eqt 2,eqt β,Real.rpow_two]; ring
        have ht : 0 ≤ w*(x^2+p.2*x^β) :=
          mul_nonneg (hε.1.trans hew) (add_nonneg (sq_nonneg _)
            (mul_nonneg hp.2.1 (Real.rpow_nonneg hx0.le _)))
        exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right hDD ht])
      · apply widen hLD
        apply cvt
        convert hm using 1 <;> (try dsimp only [x]) <;> congr 1 <;> ring
    have H := scalar_normalized_lower_differences hCN.le hDN hx0 hx1 hβ hα
      (show p.2 ∈ Icc (0:ℝ) 1 from ⟨hp.2.1,hp.2.2.trans hW.2⟩) hε hew (y p) (yE p)
    dsimp only at H
    have hpow := hscale p hp
    have hh := H (by simpa only [← hpow] using (hraw p hp).1) hrawDiff i
    simpa only [← hpow,w,mul_assoc] using hh

end CriticalCollapse.Remainder
