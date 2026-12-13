module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FrozenM1
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripM2
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIRows
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerCut

@[expose] public section

namespace CriticalCollapse.Cond.FrozenRowConstants

open Set B0 B0x287 DoubleNull Elem Geom NCData
open FirstStripFrozen (hHatFn dVh3 dVh4)
set_option autoImplicit false

private theorem enlargeUpper {A B x w : ℝ} (h : x ≤ A*w) (hab : A ≤ B) (hw : 0 ≤ w) :
    x ≤ B*w := h.trans (mul_le_mul_of_nonneg_right hab hw)

private theorem enlargeLower {A B x w : ℝ} (h : A⁻¹*w ≤ x) (hab : A ≤ B) (ha : 0 < A)
    (hw : 0 ≤ w) : B⁻¹*w ≤ x := (mul_le_mul_of_nonneg_right (inv_anti₀ ha hab) hw).trans h

private theorem enlargeIf {A B x w ε y z : ℝ} {P : Prop} [Decidable P]
    (h : x ≤ A*w + (if P then A*ε*y*z else 0)) (hab : A ≤ B)
    (hw : 0 ≤ w) (hε : 0 ≤ ε) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ≤ B*w + (if P then B*ε*y*z else 0) := by
  apply h.trans
  apply add_le_add (mul_le_mul_of_nonneg_right hab hw)
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hε) hy) hz
  · exact le_rfl

theorem interiorM2
    (D1 : Set (ℝ × ℝ))
    (Ω2ε rε φε : ℝ × ℝ → ℝ)
    (cε αε ε uEps c : ℝ)
    (p : ℝ × ℝ) (hR : 0 ≤ rε p) (hAbs : 0 ≤ |p.1|-|p.2|) (hε : 0 ≤ ε) :
    let row := fun C : ℝ =>
      let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
      let γε := lapseGamma D1 Ω2ε rε
      let γGε := garfinkleGamma cε
      let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
      let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
      let γBarε := lapseGammaBar D1 rε
      let e₁ε : ℝ := e1Exponent cε
      C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
      C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
      |φtε p| ≤ C * (rε p * |p.1| ^ e₁ε) ∧
      |partialU D1 φtε p| ≤ C * |p.1| ^ e₁ε ∧
      |partialV D1 lΩε p - partialV D1 lΩGε p| ≤
        C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
            |p.2| ^ (1 / 2 : ℝ)) +
          (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
            else 0) ∧
      |partialV D1 (partialV D1 (partialV D1 rε)) p| ≤
        C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
      |partialV D1 (partialV D1 (partialV D1 φtε)) p| ≤
        C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
      |partialV D1 (partialV D1 (partialV D1 lΩε)) p -
          partialV D1 (partialV D1 (partialV D1 lΩGε)) p| ≤
        C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
          (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
            else 0) ∧
      |bondiDr1 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
      |bondiDr2 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
      |bondiDr3 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
      |γBarε p| ≤ C ∧
      |bondiDr1 D1 rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
      |bondiDr2 D1 rε γBarε p| ≤
        C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
      |bondiDr3 D1 rε γBarε p| ≤
        C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
      |bondiDr1 D1 rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
      |bondiDr2 D1 rε φε p| ≤
        C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
      |bondiDr3 D1 rε φε p| ≤
        C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · exact enlargeIf h7 hab (by positivity) hε (by positivity) (by positivity)
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))
  · exact enlargeIf h10 hab (by positivity) hε (by positivity) (by positivity)
  · first
      | exact enlargeUpper h11 hab (by positivity)
      | exact enlargeLower h11 hab (by assumption) (by positivity)
      | exact le_trans h11 hab
      | exact le_trans h11 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h11 ⊢ <;> exact le_trans h11 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h12 hab (by positivity)
      | exact enlargeLower h12 hab (by assumption) (by positivity)
      | exact le_trans h12 hab
      | exact le_trans h12 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h12 ⊢ <;> exact le_trans h12 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h13 hab (by positivity)
      | exact enlargeLower h13 hab (by assumption) (by positivity)
      | exact le_trans h13 hab
      | exact le_trans h13 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h13 ⊢ <;> exact le_trans h13 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h14 hab (by positivity)
      | exact enlargeLower h14 hab (by assumption) (by positivity)
      | exact le_trans h14 hab
      | exact le_trans h14 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h14 ⊢ <;> exact le_trans h14 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h15 hab (by positivity)
      | exact enlargeLower h15 hab (by assumption) (by positivity)
      | exact le_trans h15 hab
      | exact le_trans h15 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h15 ⊢ <;> exact le_trans h15 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h16 hab (by positivity)
      | exact enlargeLower h16 hab (by assumption) (by positivity)
      | exact le_trans h16 hab
      | exact le_trans h16 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h16 ⊢ <;> exact le_trans h16 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h17 hab (by positivity)
      | exact enlargeLower h17 hab (by assumption) (by positivity)
      | exact le_trans h17 hab
      | exact le_trans h17 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h17 ⊢ <;> exact le_trans h17 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h18 hab (by positivity)
      | exact enlargeLower h18 hab (by assumption) (by positivity)
      | exact le_trans h18 hab
      | exact le_trans h18 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h18 ⊢ <;> exact le_trans h18 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h19 hab (by positivity)
      | exact enlargeLower h19 hab (by assumption) (by positivity)
      | exact le_trans h19 hab
      | exact le_trans h19 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h19 ⊢ <;> exact le_trans h19 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h20 hab (by positivity)
      | exact enlargeLower h20 hab (by assumption) (by positivity)
      | exact le_trans h20 hab
      | exact le_trans h20 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h20 ⊢ <;> exact le_trans h20 (by gcongr <;> first | exact hab | positivity))

theorem powerM2
    (S1V : Set (ℝ × ℝ))
    (Ω2Veε rVeε : ℝ × ℝ → ℝ)
    (Hhat coordVε uCVε : ℝ → ℝ)
    (cε uEps nε : ℝ)
    (p : ℝ × ℝ) :
    let row := fun C : ℝ =>
      let γVeε := lapseGamma S1V Ω2Veε rVeε
      let lΩVeε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Veε q)
      let lΩVh : ℝ × ℝ → ℝ := fun q => lΩVeε q - Hhat q.2
      C⁻¹ * |p.1| ≤ rVeε p ∧ rVeε p ≤ C * |p.1| ∧
      C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ≤ γVeε p ∧
      γVeε p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ∧
      C⁻¹ * |p.1| ^ (cε ^ 2) ≤ Ω2Veε p ∧ Ω2Veε p ≤ C * |p.1| ^ (cε ^ 2) ∧
      (p.2 ≠ coordVε uEps →
        |dVh3 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 4) +
          |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * nε - 3)) ∧
        |dVh3 S1V Hhat lΩVh p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 3) +
          |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (nε - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        |dVh4 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (4 * cε ^ 2 + 5) +
          |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (nε - 3)))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · intro hne
    obtain ⟨hr,hl,h4⟩ := h7 hne
    exact ⟨enlargeUpper hr hab (by positivity), enlargeUpper hl hab (by positivity),
      enlargeUpper h4 hab (by positivity)⟩

theorem secondM2
    (PT : Set (ℝ × ℝ))
    (rTε Ω2Tε : ℝ × ℝ → ℝ)
    (tildeV : ℝ → ℝ)
    (uEps c N : ℝ)
    (p : ℝ × ℝ) :
    let row := fun C : ℝ =>
      let q : ℝ × ℝ := (p.1, tildeV p.2)
      let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
      C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ≤ partialV PT rTε q ∧
      partialV PT rTε q ≤ C * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ∧
      C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |p.1| ^ (c ^ 2) ∧
      |partialV PT (partialV PT (partialV PT lΩTε)) q| ≤
        C * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|p.1| ^ (3 * c ^ 2 + 3) + |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |q.2| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
      |partialV PT (partialV PT (partialV PT (partialV PT rTε))) q| ≤
        C * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|p.1| ^ (4 * c ^ 2 + 5) +
            |p.1| ^ (c ^ 2 + 2) * |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |q.2| ^ (N - 3) +
            (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) * |q.2| ^ (N - 3) *
              |uEps| ^ (-(1 / 2) : ℝ))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))

theorem exteriorM2
    (PT : Set (ℝ × ℝ))
    (rTε Ω2Tε φTε : ℝ × ℝ → ℝ)
    (c : ℝ)
    (p : ℝ × ℝ) :
    let row := fun C : ℝ =>
      |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
      C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
      partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
      |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
      |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
      |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ)
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h7 hab (by positivity)
      | exact enlargeLower h7 hab (by assumption) (by positivity)
      | exact le_trans h7 hab
      | exact le_trans h7 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h7 ⊢ <;> exact le_trans h7 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))

theorem interiorM3
    (D1 D_bg : Set (ℝ × ℝ))
    (Ω2ε rε φε Ω2 r φ : ℝ × ℝ → ℝ)
    (ε c N η α : ℝ)
    (p : ℝ × ℝ) (hR : 0 ≤ r p) (hε : 0 ≤ ε) :
    let row := fun C : ℝ =>
      let γε := lapseGamma D1 Ω2ε rε
      let γ_bg := lapseGamma D_bg Ω2 r
      let γBarε := lapseGammaBar D1 rε
      let γBar_bg := lapseGammaBar D_bg r
      |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
      |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
        C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
      |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
        C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
      |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
      |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
        C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
      |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
        C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
      |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
        C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
      |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
        C * (ε * r p * |p.2| ^ (-1 : ℝ) *
          |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
      |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
        C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
      |bondiDr1 D1 rε (partialU D1 φε) p -
          (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
        C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h7 hab (by positivity)
      | exact enlargeLower h7 hab (by assumption) (by positivity)
      | exact le_trans h7 hab
      | exact le_trans h7 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h7 ⊢ <;> exact le_trans h7 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h10 hab (by positivity)
      | exact enlargeLower h10 hab (by assumption) (by positivity)
      | exact le_trans h10 hab
      | exact le_trans h10 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h10 ⊢ <;> exact le_trans h10 (by gcongr <;> first | exact hab | positivity))

theorem powerM3
    (D1 D_bg : Set (ℝ × ℝ))
    (Ω2ε rε φε Ω2 r φ : ℝ × ℝ → ℝ)
    (n : ℕ)
    (ε η α : ℝ)
    (p : ℝ × ℝ) (hε : 0 ≤ ε) :
    let row := fun C : ℝ =>
      let V := coordV n p.2
      let γε := lapseGamma D1 Ω2ε rε
      let γ_bg := lapseGamma D_bg Ω2 r
      let γBarε := lapseGammaBar D1 rε
      let γBar_bg := lapseGammaBar D_bg r
      |γε p - γ_bg p| ≤ C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
        C * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
        C * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |γBarε p - γBar_bg p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
      |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
        C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
        C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
        C * (ε * |p.1| ^ (1 - α - η)) ∧
      |bondiDr1 D1 rε (partialU D1 φε) p -
          (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h7 hab (by positivity)
      | exact enlargeLower h7 hab (by assumption) (by positivity)
      | exact le_trans h7 hab
      | exact le_trans h7 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h7 ⊢ <;> exact le_trans h7 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h10 hab (by positivity)
      | exact enlargeLower h10 hab (by assumption) (by positivity)
      | exact le_trans h10 hab
      | exact le_trans h10 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h10 ⊢ <;> exact le_trans h10 (by gcongr <;> first | exact hab | positivity))

theorem secondM3
    (PT P_bg_full : Set (ℝ × ℝ))
    (rTε Ω2Tε φTε Ω2V_full rV_full φV_full : ℝ × ℝ → ℝ)
    (tildeV : ℝ → ℝ)
    (ε η tildeVEps α : ℝ)
    (p : ℝ × ℝ) (hε : 0 ≤ ε) :
    let row := fun C : ℝ =>
      let u := p.1
      let qε : ℝ × ℝ := (u, tildeV p.2)
      let γTε := lapseGamma PT Ω2Tε rTε
      let γV_bg := lapseGamma P_bg_full Ω2V_full rV_full
      let γBarTε := lapseGammaBar PT rTε
      let γBarV_bg := lapseGammaBar P_bg_full rV_full
      |γTε qε - γV_bg p| ≤
        C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |bondiDr1 PT rTε γTε qε - bondiDr1 P_bg_full rV_full γV_bg p| ≤
        C * (ε * |u| ^ (-3 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |bondiDr2 PT rTε γTε qε - bondiDr2 P_bg_full rV_full γV_bg p| ≤
        C * (ε * |u| ^ (-4 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |γBarTε qε - γBarV_bg p| ≤ C * (ε * |u| ^ (2 - η)) ∧
      |bondiDr1 PT rTε γBarTε qε - bondiDr1 P_bg_full rV_full γBarV_bg p| ≤
        C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |bondiDr2 PT rTε γBarTε qε - bondiDr2 P_bg_full rV_full γBarV_bg p| ≤
        C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |bondiDr1 PT rTε φTε qε - (1 - ε) * bondiDr1 P_bg_full rV_full φV_full p| ≤
        C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |bondiDr2 PT rTε φTε qε - (1 - ε) * bondiDr2 P_bg_full rV_full φV_full p| ≤
        C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
      |partialU PT φTε qε - (1 - ε) * partialU P_bg_full φV_full p| ≤
        C * (ε * |u| ^ (1 - α - η)) ∧
      |bondiDr1 PT rTε (partialU PT φTε) qε -
          (1 - ε) * bondiDr1 P_bg_full rV_full (partialU P_bg_full φV_full) p| ≤
        C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h7 hab (by positivity)
      | exact enlargeLower h7 hab (by assumption) (by positivity)
      | exact le_trans h7 hab
      | exact le_trans h7 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h7 ⊢ <;> exact le_trans h7 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h10 hab (by positivity)
      | exact enlargeLower h10 hab (by assumption) (by positivity)
      | exact le_trans h10 hab
      | exact le_trans h10 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h10 ⊢ <;> exact le_trans h10 (by gcongr <;> first | exact hab | positivity))

theorem exteriorM3
    (PT P_bg : Set (ℝ × ℝ))
    (rTε Ω2Tε φTε Ω2V rV φV : ℝ × ℝ → ℝ)
    (ε c η α : ℝ)
    (p : ℝ × ℝ) (hε : 0 ≤ ε) (hV : 0 ≤ p.2) :
    let row := fun C : ℝ =>
      let γTε := lapseGamma PT Ω2Tε rTε
      let γV_bg := lapseGamma P_bg Ω2V rV
      let γBarTε := lapseGammaBar PT rTε
      let γBarV_bg := lapseGammaBar P_bg rV
      |γTε p - γV_bg p| ≤ C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
      |bondiDr1 PT rTε γTε p - bondiDr1 P_bg rV γV_bg p| ≤
        C * (ε * |p.1| ^ (-3 - 2 * η)) ∧
      |bondiDr2 PT rTε γTε p - bondiDr2 P_bg rV γV_bg p| ≤
        C * (ε * |p.1| ^ (-4 - 2 * η)) ∧
      |γBarTε p - γBarV_bg p| ≤
        C * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
      |bondiDr1 PT rTε γBarTε p - bondiDr1 P_bg rV γBarV_bg p| ≤
        C * (ε * |p.1| ^ (-1 - 2 * η)) ∧
      |bondiDr2 PT rTε γBarTε p - bondiDr2 P_bg rV γBarV_bg p| ≤
        C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
      |bondiDr1 PT rTε φTε p - (1 - ε) * bondiDr1 P_bg rV φV p| ≤
        C * (ε * |p.1| ^ (-1 - 2 * η)) ∧
      |bondiDr2 PT rTε φTε p - (1 - ε) * bondiDr2 P_bg rV φV p| ≤
        C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
      |partialU PT φTε p - (1 - ε) * partialU P_bg φV p| ≤
        C * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
      |bondiDr1 PT rTε (partialU PT φTε) p -
          (1 - ε) * bondiDr1 P_bg rV (partialU P_bg φV) p| ≤
        C * (ε * |p.1| ^ (-2 - 2 * η))
    ∀ {A B : ℝ}, 0 < A → A ≤ B → row A → row B := by
  intro row A B ha hab h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · first
      | exact enlargeUpper h1 hab (by positivity)
      | exact enlargeLower h1 hab (by assumption) (by positivity)
      | exact le_trans h1 hab
      | exact le_trans h1 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h1 ⊢ <;> exact le_trans h1 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h2 hab (by positivity)
      | exact enlargeLower h2 hab (by assumption) (by positivity)
      | exact le_trans h2 hab
      | exact le_trans h2 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h2 ⊢ <;> exact le_trans h2 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h3 hab (by positivity)
      | exact enlargeLower h3 hab (by assumption) (by positivity)
      | exact le_trans h3 hab
      | exact le_trans h3 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h3 ⊢ <;> exact le_trans h3 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h4 hab (by positivity)
      | exact enlargeLower h4 hab (by assumption) (by positivity)
      | exact le_trans h4 hab
      | exact le_trans h4 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h4 ⊢ <;> exact le_trans h4 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h5 hab (by positivity)
      | exact enlargeLower h5 hab (by assumption) (by positivity)
      | exact le_trans h5 hab
      | exact le_trans h5 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h5 ⊢ <;> exact le_trans h5 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h6 hab (by positivity)
      | exact enlargeLower h6 hab (by assumption) (by positivity)
      | exact le_trans h6 hab
      | exact le_trans h6 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h6 ⊢ <;> exact le_trans h6 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h7 hab (by positivity)
      | exact enlargeLower h7 hab (by assumption) (by positivity)
      | exact le_trans h7 hab
      | exact le_trans h7 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h7 ⊢ <;> exact le_trans h7 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h8 hab (by positivity)
      | exact enlargeLower h8 hab (by assumption) (by positivity)
      | exact le_trans h8 hab
      | exact le_trans h8 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h8 ⊢ <;> exact le_trans h8 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h9 hab (by positivity)
      | exact enlargeLower h9 hab (by assumption) (by positivity)
      | exact le_trans h9 hab
      | exact le_trans h9 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h9 ⊢ <;> exact le_trans h9 (by gcongr <;> first | exact hab | positivity))
  · first
      | exact enlargeUpper h10 hab (by positivity)
      | exact enlargeLower h10 hab (by assumption) (by positivity)
      | exact le_trans h10 hab
      | exact le_trans h10 (by gcongr <;> first | exact hab | positivity)
      | (split_ifs at h10 ⊢ <;> exact le_trans h10 (by gcongr <;> first | exact hab | positivity))

end CriticalCollapse.Cond.FrozenRowConstants
