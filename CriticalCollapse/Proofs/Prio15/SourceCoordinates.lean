module

public import CriticalCollapse.Proofs.Prio15.GaugeTransport
public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull B0x287 B0ChainB

section
variable {n : ℕ} {Λ κ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (ha : a < 0) (hb : 0 < b)

/- The two named inputs below retain the complete source conclusions:
B0-SOL,, and B0-EXTPOS, L.431–435.
These are auxiliary source helpers, not a GT-35 root under substituted DEPS. -/
variable (hB0SOL :
    IsDoubleNullSolution 3 Λ (b0P n a b) Ω r φ ∧
    (∀ k : ℕ,
      ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
    ∀ u ∈ Ico a 0,
      r (u, b0VGamma n u) = 0 ∧
      hawkingMass Λ (b0P n a b) Ω r (u, b0VGamma n u) = 0 ∧
      φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
      partialV (b0P n a b) r (u, b0VGamma n u) /
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
variable (hB0EXTPOS : ∀ p ∈ regionExt a b,
    κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a b) r p ∧
    0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ ha hb hB0SOL hB0EXTPOS

/-- Source-coordinate helper for Graph node GT-35: all closed-cone positivity and smooth h clauses follow from
the two complete auxiliary source inputs; the normalized derivative has
the exact limit H'(0)/(2n). No raw cone-positivity input is retained. -/
theorem gt35_sourceCoordinates_of_inputs :
    let J := Icc (b0VGamma n a) b
    let H : ℝ → ℝ := fun V => 2 * r (a, V)
    let f : ℝ → ℝ := fun s => H (b0VGamma n s)
    ContDiffOn ℝ 4 H J ∧
    (∀ V ∈ J, derivWithin H J V = 2 * partialV (b0P n a b) r (a, V) ∧
      0 < derivWithin H J V) ∧
    H (b0VGamma n a) = 0 ∧
    (∀ k : ℕ, ContDiffOn ℝ k f (Ico a 0)) ∧
    Tendsto (fun s => derivWithin f (Ico a 0) s / |s| ^ (-(b0c n ^ 2)))
      (𝓝[<] 0) (𝓝 (derivWithin H J 0 / (2 * (n : ℝ)))) ∧
    Tendsto (derivWithin f (Ico a 0)) (𝓝[<] 0) atTop := by
  intro J H f
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ ha hB0SOL hB0EXTPOS hb
  exact ⟨hFF.1, hFF.2.1, hFF.2.2.1, hFF.2.2.2.1,
    gt35_negativeDerivative_normalized hn ha hb hFF.1,
    hFF.2.2.2.2.2.2.2⟩

/-- Source-solution helper for Graph node GT-35: the complete SOL and EXTPOS inputs construct the actual C3
model solution on the entire truncated triangle, with the normalized cone.
This does not claim the remaining lapse-limit clause of the graph node. -/
theorem gt35_sourceSolution_of_inputs :
    let J := Icc (b0VGamma n a) b
    let H : ℝ → ℝ := fun V => 2 * r (a, V)
    let f : ℝ → ℝ := fun s => H (b0VGamma n s)
    let fi := Function.invFunOn f (Ico a 0)
    let Hi := Function.invFunOn H J
    let R := r (a, b)
    let t0 := H 0
    let D0 := {p ∈ domainOfDependence R | p.1 < t0}
    let rm : ℝ × ℝ → ℝ := fun p => r (fi p.1, Hi p.2)
    let φm : ℝ × ℝ → ℝ := fun p => φ (fi p.1, Hi p.2)
    let Ωm : ℝ × ℝ → ℝ := fun p => Ω (fi p.1, Hi p.2) /
      (derivWithin f (Ico a 0) (fi p.1) * derivWithin H J (Hi p.2))
    IsIncrDiffeoOn 4 H Hi J (Icc 0 (2 * R)) ∧
    IsIncrDiffeoOn 4 f fi (Ico a 0) (Ico 0 t0) ∧
    0 < t0 ∧ t0 < 2 * R ∧
    (fun p : ℝ × ℝ => (f p.1, H p.2)) '' b0P n a b = D0 ∧
    IsDoubleNullSolution 3 Λ D0 Ωm rm φm ∧
    (∀ p ∈ b0P n a b,
      rm (f p.1, H p.2) = r p ∧ φm (f p.1, H p.2) = φ p ∧
      Ωm (f p.1, H p.2) = Ω p /
        (derivWithin f (Ico a 0) p.1 * derivWithin H J p.2)) ∧
    (∀ v ∈ Icc 0 (2 * R), rm (0, v) = v / 2) := by
  intro J H f fi Hi R t0 D0 rm φm Ωm
  obtain ⟨hH, hdH, hz, -⟩ := gt35_sourceCoordinates_of_inputs hn hΛ ha hb hB0SOL hB0EXTPOS
  have hpos : ∀ V ∈ J, 0 < partialV (b0P n a b) r (a, V) := by
    intro V hV
    have he := hdH V hV
    linarith [he.1, he.2]
  have hv : r (a, b0VGamma n a) = 0 := by
    change 2 * r (a, b0VGamma n a) = 0 at hz
    linarith
  have ht := gt35_solutionTransport hn ha hb hB0SOL.1 hpos hv
  exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2.2.1⟩

end
end CriticalCollapse.Prio15
