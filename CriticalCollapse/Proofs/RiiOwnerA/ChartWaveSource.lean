module

public import CriticalCollapse.Proofs.Riia291.ChartIdentity
public import CriticalCollapse.Proofs.Rii283.ChartWave
public import CriticalCollapse.Proofs.Rii283.WaveNormalization
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): the mixed derivative of a difference transported from two
actual source carriers. The ambient continuation and approximate-field domains
may differ, as required by the source energy consumers. -/
lemma mixed_pullback_sub {n : ℕ} {P S R : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P) (hS : UniqueDiffOn ℝ S) (hR : UniqueDiffOn ℝ R)
    (hneg : ∀ q ∈ P, q.2 < 0)
    (hmapS : MapsTo (Eiib299.chartW n) P S) (hmapR : MapsTo (Eiib299.chartW n) P R)
    (hf : ContDiffOn ℝ 2 f S) (hg : ContDiffOn ℝ 2 g R) :
    let w := Eiib299.chartW n
    let ψ : ℝ × ℝ → ℝ := fun q => f (w q) - g (w q)
    ContDiffOn ℝ 2 ψ P ∧ ∀ q ∈ P,
      partialU P (partialV P ψ) q =
        (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) *
          (partialU S (partialV S f) (w q) - partialU R (partialV R g) (w q)) := by
  intro w ψ
  have hw : ContDiffOn ℝ 2 w P := by
    have H : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (q.1, -(-q.2) ^ (2 * n))) P :=
      contDiffOn_fst.prodMk ((contDiffOn_snd.neg.pow _).neg)
    exact H.congr (fun q hq => by simp only [w, Eiib299.chartW, abs_of_neg (hneg q hq)])
  have hfP : ContDiffOn ℝ 2 (fun q => f (w q)) P := hf.comp hw hmapS
  have hgP : ContDiffOn ℝ 2 (fun q => g (w q)) P := hg.comp hw hmapR
  have hfirst : EqOn (partialV P ψ)
      (fun q => partialV P (fun z => f (w z)) q - partialV P (fun z => g (w z)) q) P := by
    intro q hq
    exact partialV_sub (hP q hq) (hfP.differentiableOn (by norm_num) q hq)
      (hgP.differentiableOn (by norm_num) q hq)
  refine ⟨hfP.sub hgP, ?_⟩
  intro q hq
  rw [partialU_congr hfirst hq, partialU_sub (hP q hq)
    ((contDiffOn_partialV (n := 1) hfP hP).differentiableOn one_ne_zero q hq)
    ((contDiffOn_partialV (n := 1) hgP hP).differentiableOn one_ne_zero q hq),
    Rii283.mixed_pullback_chart hP hneg hmapS (hf.differentiableOn (by norm_num))
      ((contDiffOn_partialV (n := 1) hf hS).differentiableOn one_ne_zero) hq,
    Rii283.mixed_pullback_chart hP hneg hmapR (hg.differentiableOn (by norm_num))
      ((contDiffOn_partialV (n := 1) hg hR).differentiableOn one_ne_zero) hq]
  ring

/-- Graph nodes P:main-proposition-region-ii#difference-equation-psi and the
A1/A2 energy improvements (arXiv v1 L.1539–1550): complete normalized chart equation
for an actual continuation carrier. Radius nonvanishing is a local adapter
input, to be derived from the consumers' preliminary bound; it is not inserted
into the isolated graph-node contract. -/
theorem differenceEquationPsi_actual_chart {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {P S : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P)
    (hSol : IsDoubleNullSolution 2 Λ S Ω2 r φ)
    (hmapS : MapsTo (Eiib299.chartW n) P S)
    (hmapR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn))
    (hneg : ∀ q ∈ P, q.2 < 0)
    (hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn))
    (hr : ∀ q ∈ P, r (Eiib299.chartW n q) ≠ 0) :
    let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let a : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialU S r q - (-q.1 / 2)⁻¹ * (-(1 / 2))
    let b : ℝ × ℝ → ℝ := fun q => (r q)⁻¹ * partialV S r q - (-q.1 / 2)⁻¹ * dvRA c Λ q
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let A : ℝ × ℝ → ℝ := fun q => a (w q)
    let B : ℝ × ℝ → ℝ := fun q => weight q * b (w q)
    let theta : ℝ × ℝ → ℝ := fun q => 2 * (n : ℝ) * weight q * partialV R φa (w q)
    let eta : ℝ × ℝ → ℝ := fun q => partialU R φa (w q)
    ContDiffOn ℝ 2 ψ P ∧ ∀ q ∈ P,
      2 * partialU P (partialV P ψ) q - |q.1|⁻¹ * partialV P ψ q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * n - 1) +
          kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) * partialU P ψ q =
        2 * (n : ℝ) * Riia291.chartError n F A B theta eta (partialU P ψ) (partialV P ψ) q := by
  intro R w ψ Fa a b weight F A B theta eta
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hφ : ContDiffOn ℝ 2 φ S := hSol.2.2.2.2.1
  obtain ⟨hψ, hmix⟩ := mixed_pullback_sub hP hSol.2.1 hR hneg hmapS hmapR hφ hφa
  have herr := Riia291.differenceEquationPsi_chart_error_identity hn hP hneg hmapS hmapR
    (hφ.differentiableOn (by norm_num)) (hφa.differentiableOn (by norm_num))
    (Fa := Fa) (a := a) (b := b)
  refine ⟨hψ, ?_⟩
  intro q hq
  have hwave := (hSol.2.2.2.2.2.2 _ (hmapS hq)).1
  have hwave' := (Rii283.wave_normalization_iff hwave).2 (fun hz => False.elim (hr q hq hz))
  have hu0 : q.1 < 0 := (hmapR hq).2.1
  have hchain := Eiib299.partials_pullback_sub (hP q hq) (hneg q hq) hmapS hmapR
    (hφ.differentiableOn (by norm_num) _ (hmapS hq))
    (hφa.differentiableOn (by norm_num) _ (hmapR hq))
  have hcoef := Rii283.differenceEquationPsi_chart_coefficient (Λ := Λ) hn hc hu0 (hneg q hq)
  have hru : (-q.1 / 2)⁻¹ * (-(1 / 2)) = -|q.1|⁻¹ := by
    rw [abs_of_neg hu0]
    field_simp
  have he := herr q hq
  change Riia291.chartError n F A B theta eta (partialU P ψ) (partialV P ψ) q =
    weight q * (-Fa (w q) - a (w q) * partialV S φ (w q) - b (w q) * partialU S φ (w q)) at he
  rw [he, hmix q hq, hchain.1, hchain.2, ← hcoef]
  dsimp only [Fa, a, b, weight, w, Eiib299.chartW] at hwave' ⊢
  dsimp only [R]
  linear_combination (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) * hwave' -
    (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) *
      (partialV S φ (q.1, -|q.2| ^ (2 * n)) -
        partialV (regionII c Λ uIn) φa (q.1, -|q.2| ^ (2 * n))) * hru

end CriticalCollapse.RiiOwnerA
