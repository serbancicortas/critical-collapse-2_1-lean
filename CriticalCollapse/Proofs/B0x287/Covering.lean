module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 Elem

/-- The centre curve in the `(u,V)` chart, and L.27. -/
noncomputable def gammaP (n : ℕ) (uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ p.2 = b0VGamma n p.1}

/-- The paper squared lapse in `(u,v)` obtained from the barred lapse in `(u,V)`;
: `Ω² = Ωbar²/(2n|V|^(2n-1))` on `v<0`. -/
noncomputable def paperLapse (n : ℕ) (Ω2 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 (toUV n p) / (2 * (n : ℝ) * |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1))

/-- Graph node COV-BG-POS: the full B0-RPOS conclusion
on the selected background implies positivity on every fixed exterior slice. -/
theorem covBgPos_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ} {r : ℝ × ℝ → ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    ∀ u ∈ Ico uIn 0, 0 < r (u, Vflat) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hB0RPOS.2 (u, Vflat) ⟨hu.1, hu.2, hVflat.1.le, hVflat.2.le⟩
  exact h3.trans_le (h2.trans h1)

/-- Graph node COV-R0: the background radius at the initial
cone and fixed cutoff is positive. This quantity is fixed before any target radius
is quantified; the statement has no target-radius parameter. -/
theorem covR0_of_inputs {uIn Vflat : ℝ} {r : ℝ × ℝ → ℝ} (huIn : uIn < 0)
    (hCOVBGPOS : ∀ u ∈ Ico uIn 0, 0 < r (u, Vflat)) :
    0 < r (uIn, Vflat) :=
  hCOVBGPOS uIn ⟨le_rfl, huIn⟩

/-- Graph node COV-BG-CONT: restricting the radius in
the full B0-SOL conclusion to a fixed exterior slice gives classical C4 on the
half-open initial interval, including its left endpoint in the within-domain sense. -/
theorem covBgCont_of_inputs {n : ℕ} {Λ uIn V0 Vflat : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) :
    ContDiffOn ℝ 4 (fun u => r (u, Vflat)) (Ico uIn 0) := by
  have hr : ContDiffOn ℝ 4 r (b0P n uIn V0) := hB0SOL.1.2.2.2.1
  apply hr.comp (contDiffOn_id.prodMk contDiffOn_const)
  intro u hu
  exact ⟨hu.1, hu.2, (b0Vchart_neg (n := n) hu.2).le.trans hVflat.1.le,
    hVflat.2.le⟩

end CriticalCollapse.B0x287
