module

public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-BG-CE (RR-O2 §3.2–3.3; BG-CEPS §1, B1–B5): extract the
four background bounds with a constant chosen before `uIn` and `ε`. The explicit
input `hBgCeps` is the unproved predecessor BG-CEPS, including all five clauses,
the more precise logarithmic expansion, and the relative scalar-derivative form.
The family domains retain the frozen within-domain derivatives. -/
theorem o2BgCe_of_inputs
    (n : ℕ) (_hn : 4 ≤ n) (c Λ : ℝ) (_hΛ : Λ < 0)
    (_hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (D : ℝ → Set (ℝ × ℝ)) (Ω2 r φ : ℝ → ℝ × ℝ → ℝ)
    (hBgCeps : ∃ uBG > 0, ∃ εBG > 0, ∃ C > 0, ∀ uIn ∈ Ico (-uBG) 0,
      ∀ ε ∈ Ioc 0 εBG, Elem.uEps ε ∈ Ico uIn 0 →
      ∀ u ∈ Icc uIn (Elem.uEps ε),
      let v := vCurve ((1 - ε) * c) Λ u
      let p : ℝ × ℝ := (u, v)
      let γ := Model2.renormLapse (D uIn) (Ω2 uIn) (r uIn)
      |partialV (D uIn) (fun q => Real.log (γ q)) p - c ^ 2 / (|v|)| ≤
          C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |v| ∧
      (C⁻¹ * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1))) ≤ γ p ∧
        γ p ≤ C * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1)))) ∧
      |Real.log (γ p) - (Real.log 2 -
          2 * c ^ 2 * Real.log (4 * Real.sqrt |v / u|))| ≤
          C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) ∧
      |partialV (D uIn) (r uIn) p - 1 / 2| ≤
          C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) ∧
      partialV (D uIn) (r uIn) p ∈ Icc (1 / 4) (3 / 4) ∧
      |r uIn p - |u| / 2| ≤ C * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) ∧
      |partialU (D uIn) (r uIn) p + 1 / 2| ≤ C * |u| ^ (2 : ℕ) ∧
      |partialV (D uIn) (φ uIn) p - c / (|v| + Real.sqrt |u * v|)| ≤
          C * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1)) ∧
      ∃ e : ℝ, |e| ≤ C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) ∧
        partialV (D uIn) (φ uIn) p = c / (|v| + Real.sqrt |u * v|) * (1 + e)) :
    ∃ uBG > 0, ∃ εBG > 0, ∃ C > 0, ∀ uIn ∈ Ico (-uBG) 0,
      ∀ ε ∈ Ioc 0 εBG, Elem.uEps ε ∈ Ico uIn 0 →
      ∀ u ∈ Icc uIn (Elem.uEps ε),
      let v := vCurve ((1 - ε) * c) Λ u
      let p : ℝ × ℝ := (u, v)
      let γ := Model2.renormLapse (D uIn) (Ω2 uIn) (r uIn)
      |partialV (D uIn) (fun q => Real.log (γ q)) p - c ^ 2 / (|v|)| ≤
          C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |v| ∧
      (C⁻¹ * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1))) ≤ γ p ∧
        γ p ≤ C * |u| ^ (-(c ^ 2 * (((1 - ε) * c) ^ 2 + 1)))) ∧
      partialV (D uIn) (r uIn) p ∈ Icc (1 / 4) 1 ∧
      |r uIn p - |u| / 2| ≤ C * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) := by
  obtain ⟨uBG, huBG, εBG, hεBG, C, hC, hBg⟩ := hBgCeps
  refine ⟨uBG, huBG, εBG, hεBG, C, hC, ?_⟩
  intro uIn huIn ε hε huε u hu
  obtain ⟨h1, h2, _, _, h3, h4, _⟩ := hBg uIn huIn ε hε huε u hu
  exact ⟨h1, h2, ⟨h3.1, h3.2.trans (by norm_num)⟩, h4⟩

end CriticalCollapse.O2Chain
