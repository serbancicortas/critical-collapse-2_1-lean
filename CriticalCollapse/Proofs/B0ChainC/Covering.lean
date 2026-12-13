module

public import CriticalCollapse.Proofs.B0x287.Covering

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set B0 Elem B0x287

/-- Graph node COV-BG-POS: the full B0-RPOS conclusion
on the selected background implies positivity on every fixed exterior slice. -/
theorem covBgPos_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ} {r : ℝ × ℝ → ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    ∀ u ∈ Ico uIn 0, 0 < r (u, Vflat) :=
  B0x287.covBgPos_of_inputs hVflat hB0RPOS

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
    ContDiffOn ℝ 4 (fun u => r (u, Vflat)) (Ico uIn 0) :=
  B0x287.covBgCont_of_inputs hVflat hB0SOL

/-- Graph node COV-R0 (COVERING L.77): apply the COV-BG-POS proof at the fixed initial cone.
The full RPOS conclusion is
retained, and the statement contains no later target-radius parameter. -/
theorem covR0_fromRpos_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ} {r : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hVflat : Vflat ∈ Ioo 0 V0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) :
    0 < r (uIn,Vflat) :=
  covR0_of_inputs huIn (covBgPos_of_inputs hVflat hB0RPOS)

end CriticalCollapse.B0ChainC
