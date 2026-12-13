module

public import CriticalCollapse.Proofs.GtCt14b.Picard
public import CriticalCollapse.Proofs.GtCt14.Assembly
public import CriticalCollapse.Proofs.GtCt14.Gamma
public import CriticalCollapse.Proofs.Loc4b.D1Third

/-!
# GT-CT-14, step 1: the ball `𝔅(M̄)`, its closedness, and existence from steps 4–5

. `gtCt14Ball Λ t₀ δ F M` is the set `𝔅` of triples
`X = (r, ω, φ) ∈ C³ × C² × C²(Δ_J)` with the Γ-conditions of L.338–339 and the bounds of L.340
(written for every ordered coordinate partial of the top order, within `Δ_J`):
`|∂³ r| ≤ M` (equivalently `|∂³(r − ρ)| ≤ M`), `|∂² ω| ≤ M`, `|∂² φ − ∂² A[F]| ≤ 1`.

Γ-values (L.338–339): the ω value `ω_ρρ = F′² + 2|Λ|` is written `(∂_t A[F])² + 2|Λ|` (on Γ,
`A[F] = F`), and the φ value `φ_ρρ = ½F″` is written `∂_ρ² A[F]` (GT-13(a) gives `∂_ρ²A[F] = ½F″`
on Γ); both are independent of `X`, which is what step 1 uses.

`gtCt14_exists_of_steps45` reduces existence to the invariance bounds of step 4, the contraction
of step 5, and nonemptiness (LOCEX-CLOSE C3). It is an intermediate reduction, not a node claim.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R SmallSet2.Unique

/-- The top-order bounds of the ball `𝔅(M)`. -/
def BallBounds (t₀ δ : ℝ) (F : ℝ → ℝ) (M : ℝ) (X : Triple) : Prop :=
  (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M) ∧
  (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M) ∧
  (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p -
      pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (centreA F)) p| ≤ 1)

/-- The Γ-conditions of the ball. -/
def BallGamma (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (X : Triple) : Prop :=
  ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ →
    X.1 (0, t) = 0 ∧ partialU (deltaJ t₀ δ) X.1 (0, t) = 1 ∧
    partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1) (0, t) = 0 ∧
    partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1)) (0, t) =
      2 * |Λ| ∧
    X.2.1 (0, t) = 0 ∧ partialU (deltaJ t₀ δ) X.2.1 (0, t) = 0 ∧
    partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.1) (0, t) =
      partialV (deltaJ t₀ δ) (centreA F) (0, t) ^ 2 + 2 * |Λ| ∧
    X.2.2 (0, t) = F t ∧ partialU (deltaJ t₀ δ) X.2.2 (0, t) = 0 ∧
    partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2) (0, t) =
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (centreA F)) (0, t)

/-- The closed set `𝔅(M)` of. -/
def gtCt14Ball (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (M : ℝ) : Set Triple :=
  {X | (ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ)) ∧ BallGamma Λ t₀ δ F X ∧ BallBounds t₀ δ F M X}

theorem UniformJetLimit.pd {T : Set (ℝ × ℝ)} {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : UniformJetLimit (n + 1) T fs f) (d : Bool) :
    UniformJetLimit n T (fun k => Loc4b.pd T d (fs k)) (Loc4b.pd T d f) := by
  cases d
  · simpa [Loc4b.pd] using h.2.2
  · simpa [Loc4b.pd] using h.2.1

theorem UniformJetLimit.at {T : Set (ℝ × ℝ)} {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (h : UniformJetLimit n T fs f) {p : ℝ × ℝ} (hp : p ∈ T) :
    Tendsto (fun k => fs k p) atTop (𝓝 (f p)) :=
  h.tendsto.tendsto_at hp

/-- Step 1 (L.343): `𝔅(M)` is closed under uniform convergence of the `C³ × C² × C²` jets. -/
theorem gtCt14Ball_closed {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (Xs : ℕ → Triple) (X : Triple)
    (hXs : ∀ k, Xs k ∈ gtCt14Ball Λ t₀ δ F M)
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ)) (hl : TripleJetLimit (deltaJ t₀ δ) Xs X) :
    X ∈ gtCt14Ball Λ t₀ δ F M := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨hl1, hl2, hl3⟩ := hl
  have eqlim : ∀ {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {c : ℝ} {p : ℝ × ℝ},
      Tendsto (fun k => fs k p) atTop (𝓝 (f p)) → (∀ k, fs k p = c) → f p = c := by
    intro fs f c p ht hc
    exact tendsto_nhds_unique ht (by simp only [hc]; exact tendsto_const_nhds)
  have lelim : ∀ {a : ℕ → ℝ} {b c : ℝ}, Tendsto a atTop (𝓝 b) → (∀ k, |a k| ≤ c) → |b| ≤ c :=
    fun ht hc => le_of_tendsto ht.abs (Eventually.of_forall hc)
  refine ⟨⟨hr, hω, hφ⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have g := fun k => (hXs k).2.1 t ht
    refine ⟨eqlim (hl1.at ht) fun k => (g k).1, eqlim ((hl1.pd true).at ht) fun k => (g k).2.1,
      eqlim (((hl1.pd true).pd true).at ht) fun k => (g k).2.2.1,
      eqlim ((((hl1.pd true).pd true).pd true).at ht) fun k => (g k).2.2.2.1,
      eqlim (hl2.at ht) fun k => (g k).2.2.2.2.1,
      eqlim ((hl2.pd true).at ht) fun k => (g k).2.2.2.2.2.1,
      eqlim (((hl2.pd true).pd true).at ht) fun k => (g k).2.2.2.2.2.2.1,
      eqlim (hl3.at ht) fun k => (g k).2.2.2.2.2.2.2.1,
      eqlim ((hl3.pd true).at ht) fun k => (g k).2.2.2.2.2.2.2.2.1,
      eqlim (((hl3.pd true).pd true).at ht) fun k => (g k).2.2.2.2.2.2.2.2.2⟩
  · intro p hp d₁ d₂ d₃
    exact lelim ((((hl1.pd d₃).pd d₂).pd d₁).at hp) fun k => (hXs k).2.2.1 p hp d₁ d₂ d₃
  · intro p hp d₁ d₂
    exact lelim (((hl2.pd d₂).pd d₁).at hp) fun k => (hXs k).2.2.2.1 p hp d₁ d₂
  · intro p hp d₁ d₂
    exact lelim ((((hl3.pd d₂).pd d₁).at hp).sub tendsto_const_nhds)
      fun k => (hXs k).2.2.2.2 p hp d₁ d₂

/-- On `𝔅(M)` with `Mδ² ≤ 2`: `R = r/ρ > 0` on `Δ_J` (L.343: `|R − 1| ≤ Mδ² ≤ ½`; here via
`r ≥ ρ/2` off Γ and `R = r_ρ = 1` on Γ). -/
theorem gtCt14Ball_Rpos {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hMδ : M * δ ^ 2 ≤ 2)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p := by
  intro p hp
  obtain ⟨⟨hr, -, -⟩, hG, hB, -, -⟩ := hX
  set D := deltaJ t₀ δ with hD
  have hq0 : ((0 : ℝ), p.2) ∈ D :=
    ⟨le_rfl, by linarith [hp.1, hp.2.1], by linarith [hp.1, hp.2.2.1],
      by linarith [hp.1, hp.2.2.2]⟩
  rcases eq_or_lt_of_le hp.1 with h0 | hpos
  · have ep : p = (0, p.2) := Prod.ext h0.symm rfl
    rw [ep, loc4R_centre, (hG p.2 hq0).2.1]
    norm_num
  · have hhalf := radius_ge_half hδ hr (fun t ht => ⟨(hG t ht).1, (hG t ht).2.1, (hG t ht).2.2.1⟩)
      (fun q hq => by simpa [Loc4b.pd] using hB q hq true true true) hMδ hp
    have hfac : X.1 p = p.1 * loc4R t₀ δ X.1 p := by
      rw [loc4R_eq_avgI]
      exact radial_primitive hδ (hr.of_le (by norm_num)) (fun t ht => (hG t ht).1) hp
    rw [hfac] at hhalf
    nlinarith

/-- Step 3 (L.349–352): `Φ` maps `𝔅(M)` (with `Mδ² ≤ 2`) into triples with the Γ-conditions,
and into `C³ × C² × C²`. -/
theorem gtCt14Map_ballGamma {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hMδ : M * δ ^ 2 ≤ 2) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    (ContDiffOn ℝ 3 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) ∧
    BallGamma Λ t₀ δ F (gtCt14Map Λ t₀ δ F X) := by
  have hR := gtCt14Ball_Rpos hδ hMδ hX
  obtain ⟨⟨hr, hω, hφ⟩, hG, -⟩ := hX
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hA : ContDiffOn ℝ 2 (centreA F) D := (centreA_props hδ hF).1
  refine ⟨gtCt14Map_regular hδ hF hr hω hφ hR, fun t ht => ?_⟩
  have g := hG t ht
  have h1 := gtCt14Map_gamma_radius_lapse (Λ := Λ) (F := F) hδ hr hω hφ ht g.1 g.2.1
    g.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1
  have h2 := gtCt14Map_gamma_scalar (Λ := Λ) hδ hF hr hφ hR (fun t' ht' => (hG t' ht').2.1) ht
    g.2.2.2.2.2.2.2.2.1
  have hV : partialV D X.2.2 (0, t) = partialV D (centreA F) (0, t) := by
    have hz : partialV D (fun q => X.2.2 q - centreA F q) (0, t) = 0 := centre_tangent_zero hδ
      ((hφ.differentiableOn two_ne_zero).sub (hA.differentiableOn two_ne_zero))
      (f := fun q => X.2.2 q - centreA F q) (fun t' ht' => by
        simp only [(hG t' ht').2.2.2.2.2.2.2.1, (centreA_props hδ hF).2.1 t' ht' |>.1, sub_self])
      ht
    rw [partialV_sub hu (hφ.differentiableOn two_ne_zero) (hA.differentiableOn two_ne_zero) ht]
      at hz
    linarith
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨-, b1, b2, b3⟩ := h2
  exact ⟨a1, a2, a3, a4, a5, a6, by rw [a7, hV], b1, b2, b3⟩

/-- Reduction of the existence clause to steps 4 and 5:
if `Mδ² ≤ 2`, `Φ` preserves the ball bounds on `𝔅(M)` (step 4), halves the `C³ × C² × C²`
distance on `𝔅(M)` (step 5) and `𝔅(M)` is nonempty (LOCEX-CLOSE C3), then `Φ` has a fixed point
in `𝔅(M)`, with `R > 0`. This is an intermediate reduction (its premises are proof steps). -/
theorem gtCt14_exists_of_steps45 {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hMδ : M * δ ^ 2 ≤ 2)
    (hinv : ∀ X ∈ gtCt14Ball Λ t₀ δ F M, BallBounds t₀ δ F M (gtCt14Map Λ t₀ δ F X))
    (hcontr : ∀ X ∈ gtCt14Ball Λ t₀ δ F M, ∀ Y ∈ gtCt14Ball Λ t₀ δ F M, ∀ ε,
      TripleDist (deltaJ t₀ δ) X Y ε →
        TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y) (ε / 2))
    (hne : (gtCt14Ball Λ t₀ δ F M).Nonempty) :
    ∃ X ∈ gtCt14Ball Λ t₀ δ F M, (∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) ∧
      EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) := by
  obtain ⟨hT, hconv, hu, -, hcl⟩ := sideTriangle_facts t₀ hδ
  obtain ⟨X, hX, hfix⟩ := picard_fixedPoint (T := deltaJ t₀ δ) hT hconv hu hcl
    (gtCt14Ball Λ t₀ δ F M) (gtCt14Map Λ t₀ δ F) (fun X hX => hX.1)
    (fun Xs X hXs hr hω hφ hl => gtCt14Ball_closed Xs X hXs hr hω hφ hl)
    (fun X hX => ⟨(gtCt14Map_ballGamma hδ hF hMδ hX).1, (gtCt14Map_ballGamma hδ hF hMδ hX).2,
      hinv X hX⟩) hcontr hne
  exact ⟨X, hX, gtCt14Ball_Rpos hδ hMδ hX, hfix⟩

end CriticalCollapse.GtCt14
