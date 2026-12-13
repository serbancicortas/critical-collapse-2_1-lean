module

public import CriticalCollapse.Proofs.BnChainC.MixedSources
public import CriticalCollapse.Proofs.BnChainC.ThirdTransport
public import CriticalCollapse.Proofs.BnChainC.ScalarPolygon

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 GGGou2

/-- Graph node BNC-08#step-4: an
explicit nondegenerate closed rectangle contains the full outgoing
characteristic from the near-centre edge, also when u=a or u=c.
It lies in the actual backward polygon and strictly off the centre. -/
theorem bnc08_characteristic_box {a c X δ : ℝ} {p : ℝ × ℝ}
    (hac : a < c) (hδ : 0 < δ) (hp : p ∈ bnc04Domain a c X) :
    let b := min c (p.1+δ/2)
    let Q := Icc a b ×ˢ Icc (p.1+δ) p.2
    a < b ∧ p.1 ∈ Icc a b ∧ Q ⊆ bnc04Domain a c X ∧
      ∀ q ∈ Q, q.1 < q.2 := by
  intro b Q
  have hab : a < b := lt_min hac (by linarith [hp.1])
  have hub : p.1 ≤ b := le_min hp.2.1 (by linarith)
  refine ⟨hab,⟨hp.1,hub⟩,?_,?_⟩
  · intro q hq
    exact ⟨hq.1.1,hq.1.2.trans (min_le_left _ _),
      by linarith [hq.1.2.trans (min_le_right c (p.1+δ/2)),hq.2.1],
      hq.2.2.trans hp.2.2.2⟩
  · intro q hq
    linarith [hq.1.2.trans (min_le_right c (p.1+δ/2)),hq.2.1]

/-- Graph node BNC-08#step-4: the
complete actual-polygon third-scalar bound, uniform over the compact
parameter family. Lower radius jets through order three and scalar
jets through order two suffice: the remaining phi_uuv row is derived
from the frozen wave equation. The local Schwarz–Peano transport is
restricted and transferred on an explicit characteristic rectangle.
No top-scalar transport derivative, rectangle or initial value is an
additional hypothesis. -/
theorem bnc08_third_scalar_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hleft : ∀ ε ∈ J, a < c ε) (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hR : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (r ε) p| ≤ C)
    (hP : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 2 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε))
        (partialU (bnc04Domain a (c ε) (X ε)) (φ ε))) p| ≤ A) :
    let B := max C (3*C^2/(m*δ))
    let S := max A (gronwallBound A (B/(2*(m*δ))) (13*B^2/(2*(m*δ))) L)
    0 ≤ S ∧ ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε))
        (partialU (bnc04Domain a (c ε) (X ε)) (φ ε))) p| ≤ S := by
  intro B S
  refine ⟨hA.trans (le_max_left _ _),?_⟩
  intro ε hε p hp
  by_cases hnearP : p.2-p.1 ≤ δ
  · exact (hnear ε hε p hp hnearP).trans (le_max_left _ _)
  have hgap : δ < p.2-p.1 := lt_of_not_ge hnearP
  let D := bnc04Domain a (c ε) (X ε)
  let b := min (c ε) (p.1+δ/2)
  let Q := Icc a b ×ˢ Icc (p.1+δ) p.2
  obtain ⟨hab,hu,hQD,hQoff⟩ := bnc08_characteristic_box (hleft ε hε) hδ hp
  have hv : p.1+δ < p.2 := by linarith
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hv)
  have hsQ := Model2.isDoubleNullSolution_mono (hs ε hε) hQD hQ
  have hpQ : p ∈ Q := ⟨hu,by constructor <;> linarith⟩
  have hρ : 0 < m*δ := mul_pos hm hδ
  have hrQ : ∀ q ∈ Q, 0 < r ε q := by
    intro q hq
    exact (mul_pos hm (sub_pos.mpr (hQoff q hq))).trans_le (hrad ε hε q (hQD hq))
  have er (w : List Bool) (hw : w.length ≤ 3) (q : ℝ × ℝ) (hq : q ∈ Q) :
      wordPartial Q w (r ε) q=wordPartial D w (r ε) q :=
    GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 w
      ((hs ε hε).2.2.2.1.of_le (by exact_mod_cast hw.trans (by norm_num : 3 ≤ 4))) hq
  have ep (w : List Bool) (hw : w.length ≤ 3) (q : ℝ × ℝ) (hq : q ∈ Q) :
      wordPartial Q w (φ ε) q=wordPartial D w (φ ε) q :=
    GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 w
      ((hs ε hε).2.2.2.2.1.of_le (by exact_mod_cast hw)) hq
  have rrow (w : List Bool) (hw : w.length ≤ 3) (q : ℝ × ℝ) (hq : q ∈ Q) :
      |wordPartial Q w (r ε) q| ≤ B := by
    rw [er w hw q hq]
    exact (hR ε hε w hw q (hQD hq)).trans (le_max_left _ _)
  have prow (w : List Bool) (hw : w.length ≤ 2) (q : ℝ × ℝ) (hq : q ∈ Q) :
      |wordPartial Q w (φ ε) q| ≤ B := by
    rw [ep w (hw.trans (by norm_num)) q hq]
    exact (hP ε hε w hw q (hQD hq)).trans (le_max_left _ _)
  have hrows (v : ℝ) (hv' : v ∈ Icc (p.1+δ) p.2) :
      m*δ ≤ r ε (p.1,v) ∧
      |wordPartial Q [false] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,true] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,true,true] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,false] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,true,false] (r ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true] (φ ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [false] (φ ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,true] (φ ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,false] (φ ε) (p.1,v)| ≤ B ∧
      |wordPartial Q [true,true,false] (φ ε) (p.1,v)| ≤ B := by
    have hq : (p.1,v) ∈ Q := ⟨hu,hv'⟩
    have hqD := hQD hq
    have hrlower : m*δ ≤ r ε (p.1,v) :=
      (mul_le_mul_of_nonneg_left (by linarith [hv'.1]) hm.le).trans (hrad ε hε _ hqD)
    have mixed := bnc08_scalar_uuv_bound hC hρ (hs ε hε) hqD hrlower
      (hR ε hε [true] (by simp) _ hqD) (hR ε hε [false] (by simp) _ hqD)
      (hR ε hε [true,true] (by simp) _ hqD) (hR ε hε [true,false] (by simp) _ hqD)
      (hP ε hε [true] (by simp) _ hqD) (hP ε hε [false] (by simp) _ hqD)
      (hP ε hε [true,true] (by simp) _ hqD) (hP ε hε [true,false] (by simp) _ hqD)
    have mixedQ : |wordPartial Q [true,true,false] (φ ε) (p.1,v)| ≤ B := by
      rw [ep _ (by simp) _ hq]
      exact mixed.trans (le_max_right _ _)
    exact ⟨hrlower,rrow [false] (by simp) _ hq,rrow [true] (by simp) _ hq,
      rrow [true,true] (by simp) _ hq,rrow [true,true,true] (by simp) _ hq,
      rrow [true,false] (by simp) _ hq,rrow [true,true,false] (by simp) _ hq,
      prow [true] (by simp) _ hq,prow [false] (by simp) _ hq,
      prow [true,true] (by simp) _ hq,prow [true,false] (by simp) _ hq,mixedQ⟩
  have hinitQ : (p.1,p.1+δ) ∈ Q := ⟨hu,le_rfl,by linarith⟩
  have hinit : |wordPartial Q [true,true,true] (φ ε) (p.1,p.1+δ)| ≤ A := by
    rw [ep _ (by simp) _ hinitQ]
    exact hnear ε hε _ (hQD hinitQ) (by dsimp; linarith)
  have est := bnc08_third_scalar_rectangle hab hv hu (hC.trans (le_max_left _ _))
    hρ hA (show p.2-(p.1+δ) ≤ L by linarith [hp.1,hp.2.2.2,hspan ε hε])
    hsQ hrQ hrows hinit p.2 ⟨by linarith,le_rfl⟩
  change |wordPartial Q [true,true,true] (φ ε) p| ≤ _ at est
  rw [ep _ (by simp) p hpQ] at est
  exact est.trans (le_max_right _ _)

end CriticalCollapse.BnChainC
