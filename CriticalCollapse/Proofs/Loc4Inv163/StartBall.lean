module

public import CriticalCollapse.Proofs.Loc4Inv163.Invariance
public import CriticalCollapse.Proofs.GtCt14c.Start
public import CriticalCollapse.Proofs.Loc4A.Main
public import CriticalCollapse.Proofs.D1K0.FirstOrder

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV: `A[F] = centreA F` in the landed carrier. -/
theorem opA_eq_centreA (F : ℝ → ℝ) : opA F = centreA F := rfl

/-- Graph node LOC4-INV: `D[H] = sideD H` in the landed carrier. -/
theorem opD_eq_sideD (H : ℝ × ℝ → ℝ) : opD H = sideD H := rfl

/-- Graph node LOC4-INV (LOC4-A time commutation): `∂_t A[F] = A[F′]` on `Δ_J`,
with `F′` the derivative of `F` within `J`. -/
theorem partialV_centreA {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    partialV (deltaJ t₀ δ) (centreA F) p = opA (derivWithin F (Icc t₀ (t₀ + δ))) p :=
  (loc4A hδ hF).2.2.2 hm hp

/-- Graph node LOC4-INV: the source lapse datum `H⁰` agrees on `Δ_J` with the
landed starting lapse source. -/
theorem H0_eqOn {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀ + δ))) :
    EqOn (H0 Λ F t₀ δ) (startLapseSource Λ t₀ δ F) (sideTriangle t₀ δ) := by
  intro p hp
  have := partialV_centreA hδ le_rfl hF (p := p) hp
  simp only [H0, startLapseSource, this]

/-- Graph node LOC4-INV: the source starting iterate agrees on `Δ_J`
with the landed starting triple of GT-CT-14. -/
theorem X0_eqOn {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀ + δ))) :
    EqOn (X0 Λ F t₀ δ).1 (startTriple Λ t₀ δ F).1 (deltaJ t₀ δ) ∧
    EqOn (X0 Λ F t₀ δ).2.1 (startTriple Λ t₀ δ F).2.1 (deltaJ t₀ δ) ∧
    EqOn (X0 Λ F t₀ δ).2.2 (startTriple Λ t₀ δ F).2.2 (deltaJ t₀ δ) := by
  refine ⟨fun p _ => rfl, fun p hp => ?_, fun p _ => rfl⟩
  exact D1K0.sideD_congr_on (H0_eqOn hδ hF) hp

/-- Graph node GT-CT-14 (ball membership depends only on values on `Δ_J`). -/
theorem ball_congr {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X Y : Triple}
    (h1 : EqOn X.1 Y.1 (deltaJ t₀ δ)) (h2 : EqOn X.2.1 Y.2.1 (deltaJ t₀ δ))
    (h3 : EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    Y ∈ gtCt14Ball Λ t₀ δ F M := by
  obtain ⟨⟨hr, hω, hφ⟩, hG, hB1, hB2, hB3⟩ := hX
  refine ⟨⟨hr.congr h1.symm, hω.congr h2.symm, hφ.congr h3.symm⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hG t ht
    have u1 := Loc4Ball156.pd_congr h1 true
    have u2 := Loc4Ball156.pd_congr u1 true
    have u3 := Loc4Ball156.pd_congr u2 true
    have w1 := Loc4Ball156.pd_congr h2 true
    have w2 := Loc4Ball156.pd_congr w1 true
    have v1 := Loc4Ball156.pd_congr h3 true
    have v2 := Loc4Ball156.pd_congr v1 true
    exact ⟨(h1 ht).symm.trans a1, (u1 ht).symm.trans a2, (u2 ht).symm.trans a3,
      (u3 ht).symm.trans a4, (h2 ht).symm.trans a5, (w1 ht).symm.trans a6,
      (w2 ht).symm.trans a7, (h3 ht).symm.trans a8, (v1 ht).symm.trans a9,
      (v2 ht).symm.trans a10⟩
  · intro p hp d₁ d₂ d₃
    rw [← Loc4Ball156.pd_congr (Loc4Ball156.pd_congr (Loc4Ball156.pd_congr h1 d₃) d₂) d₁ hp]
    exact hB1 p hp d₁ d₂ d₃
  · intro p hp d₁ d₂
    rw [← Loc4Ball156.pd_congr (Loc4Ball156.pd_congr h2 d₂) d₁ hp]
    exact hB2 p hp d₁ d₂
  · intro p hp d₁ d₂
    rw [← Loc4Ball156.pd_congr (Loc4Ball156.pd_congr h3 d₂) d₁ hp]
    exact hB3 p hp d₁ d₂

/-- Graph node LOC4-INV (clause (i)): `X⁽⁰⁾ ∈ 𝔅(𝐌)`. -/
theorem X0_mem_ball {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) :
    X0 Λ F t₀ δ ∈ gtCt14Ball Λ t₀ δ F M := by
  obtain ⟨e1, e2, e3⟩ := X0_eqOn (Λ := Λ) hδ (hF.of_le (by norm_num))
  exact ball_congr (fun p hp => (e1 hp).symm) (fun p hp => (e2 hp).symm)
    (fun p hp => (e3 hp).symm) (startTriple_mem hδ hδ1 hF hM)

end CriticalCollapse.Loc4Inv163
