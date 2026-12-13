module

public import CriticalCollapse.Proofs.Remainder.ExteriorSizeLower
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.1: project the physical first-order
size rows on the common width from the background and application
estimates on their respective ambient domains. The background radius
lower bound is derived after choosing a cone threshold. -/
theorem exterior_boot_restrict_size {q α Λ CE C CH κ : ℝ}
    (hq : 0 ≤ q) (hα : α < 2) (hCE : 0 ≤ CE) (hC : 0 < C) (hCH : 0 < CH) (hκ : 0 < κ) :
    ∃ U > 0, U ≤ 1 ∧ ∃ S > 0,
    ∀ {a b W : ℝ}, a < b → b < 0 → 0 < W → |a| ≤ U →
    ∀ {D DE : Set (ℝ × ℝ)} {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let Q := Icc a b ×ˢ Icc 0 W
    IsDoubleNullSolution 2 Λ D Ω r φ → IsDoubleNullSolution 2 Λ DE ΩE rE φE →
    Q ⊆ D → Q ⊆ DE →
    (∀ p ∈ Q,
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialV D r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      |r p| ≤ CE*|p.1| ∧ |partialU D r p| ≤ CE ∧
      |partialV D r p| ≤ CE*|p.1|^(q+2) ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU D φ p| ≤ CE*|p.1|^(-1:ℝ) ∧ |partialV D φ p| ≤ CE*|p.1|^(q+1) ∧
      |partialV D (fun p => Real.log (Ω p)) p| ≤ CE*|p.1|^(q+1)) →
    (∀ p ∈ Q,
      (2*CH)⁻¹*|p.1| ≤ rE p ∧ rE p ≤ 2*CH*|p.1| ∧
      (2*CH)⁻¹ ≤ -partialU DE rE p ∧ -partialU DE rE p ≤ 2*CH ∧
      C⁻¹*|p.1|^(q+2) ≤ partialV DE rE p ∧ partialV DE rE p ≤ C*|p.1|^(q+2) ∧
      ΩE p ≤ C*|p.1|^q ∧
      |partialU DE φE p| ≤ C*|p.1|^(-1:ℝ) ∧ |partialV DE φE p| ≤ C*|p.1|^(q+1) ∧
      |partialV DE (fun p => Real.log (ΩE p)) p| ≤ C*|p.1|^(q+1)) →
    IsDoubleNullSolution 2 Λ Q Ω r φ ∧ IsDoubleNullSolution 2 Λ Q ΩE rE φE ∧
    ∀ p ∈ Q,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧
      |r p| ≤ S*|p.1| ∧ rE p ≤ S*|p.1| ∧ |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧
      |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
      |partialV Q r p| ≤ S*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ S*|p.1|^(q+2) ∧
      0 ≤ partialV Q rE p ∧
      |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialU Q φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV Q φ p| ≤ S*|p.1|^(q+1) ∧ |partialV Q φE p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (Ω p)) p| ≤ S*|p.1|^(q+1) ∧
      |partialV Q (fun p => Real.log (ΩE p)) p| ≤ S*|p.1|^(q+1) := by
  obtain ⟨U,hU,hU1,H⟩ := exterior_size_lower hCE hκ hq hα
  let S := 4+CE+C+2*CH
  have hS : 0 < S := by dsimp [S]; positivity
  have h4S : 4 ≤ S := by dsimp [S]; linarith only [hCE,hC,hCH]
  have hCES : CE ≤ S := by dsimp [S]; linarith only [hC,hCH]
  have hCS : C ≤ S := by dsimp [S]; linarith only [hCE,hCH]
  have hCHS : 2*CH ≤ S := by dsimp [S]; linarith only [hCE,hC]
  refine ⟨U,hU,hU1,S,hS,?_⟩
  intro a b W hab hb hW haU D DE Ω r φ ΩE rE φE Q h he hD hDE hRows hRowsE
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  refine ⟨Model2.isDoubleNullSolution_mono h hD hQ,Model2.isDoubleNullSolution_mono he hDE hQ,?_⟩
  intro p hp
  let x := |p.1|
  have hpu : p.1 < 0 := hp.1.2.trans_lt hb
  have hx : 0 < x := abs_pos.mpr hpu.ne
  have hxU : x ≤ U := by
    dsimp [x]
    rw [abs_of_neg hpu]
    have H := haU
    rw [abs_of_neg (hab.trans hb)] at H
    linarith only [H,hp.1.1]
  have eqU {B : Set (ℝ × ℝ)} (hB : Q ⊆ B) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f B) :
      partialU Q f p = partialU B f p :=
    Model2.partialU_subset hB hQ hp (hf.differentiableOn one_ne_zero p (hB hp))
  have eqV {B : Set (ℝ × ℝ)} (hB : Q ⊆ B) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f B) :
      partialV Q f p = partialV B f p :=
    Model2.partialV_subset hB hQ hp (hf.differentiableOn one_ne_zero p (hB hp))
  have hLog : ContDiffOn ℝ 1 (fun p => Real.log (Ω p)) D :=
    (h.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 Ω D).log
      (fun z hz => (h.2.2.2.2.2.1 z hz).ne')
  have hLogE : ContDiffOn ℝ 1 (fun p => Real.log (ΩE p)) DE :=
    (he.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 ΩE DE).log
      (fun z hz => (he.2.2.2.2.2.1 z hz).ne')
  obtain ⟨hrErr,hvErr,hr,hu,hv,hΩ,hφu,hφv,hlog⟩ := hRows p hp
  obtain ⟨hrEl,hrEh,huEl,huEh,hvEl,hvEh,hΩE,hφEu,hφEv,hlogE⟩ := hRowsE p hp
  have hr' : |r p-x/2| ≤ CE*x^(q+2) := by
    simpa only [x,abs_of_neg hpu,neg_div,sub_neg_eq_add] using hrErr
  have hrl := (H x hx hxU (r p) (partialV D r p) hr' hvErr).1
  have huEs : partialU DE rE p ≤ 0 := by
    linarith only [huEl,show 0 < (2*CH)⁻¹ by positivity]
  have hvEs : 0 ≤ partialV DE rE p := (by positivity : 0 ≤ C⁻¹*x^(q+2)).trans hvEl
  have widen {A B t : ℝ} (H : A ≤ B*t) (HB : B ≤ S) (ht : 0 ≤ t) : A ≤ S*t :=
    H.trans (mul_le_mul_of_nonneg_right HB ht)
  rw [eqU hD (h.2.2.2.1.of_le (by norm_num)),eqV hD (h.2.2.2.1.of_le (by norm_num)),
    eqU hDE (he.2.2.2.1.of_le (by norm_num)),eqV hDE (he.2.2.2.1.of_le (by norm_num)),
    eqU hD (h.2.2.2.2.1.of_le (by norm_num)),eqV hD (h.2.2.2.2.1.of_le (by norm_num)),
    eqU hDE (he.2.2.2.2.1.of_le (by norm_num)),eqV hDE (he.2.2.2.2.1.of_le (by norm_num)),
    eqV hD hLog,eqV hDE hLogE]
  refine ⟨widen hΩ hCES (by positivity),widen hΩE hCS (by positivity),
    widen hr hCES hx.le,widen hrEh hCHS hx.le,?_,?_,hu.trans hCES,?_,
    widen hv hCES (by positivity),?_,hvEs,widen hφu hCES (by positivity),
    widen hφEu hCS (by positivity),widen hφv hCES (by positivity),
    widen hφEv hCS (by positivity),widen hlog hCES (by positivity),widen hlogE hCS (by positivity)⟩
  · exact (div_le_div_of_nonneg_left hx.le (by norm_num : (0:ℝ)<4) h4S).trans hrl
  · rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hS (by positivity)).mpr hCHS) hx.le).trans hrEl
  · rw [abs_of_nonpos huEs]
    exact huEh.trans hCHS
  · rw [abs_of_nonneg hvEs]
    exact widen hvEh hCS (by positivity)

end CriticalCollapse.Remainder
