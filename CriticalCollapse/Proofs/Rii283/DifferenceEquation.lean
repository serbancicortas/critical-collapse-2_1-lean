module

public import CriticalCollapse.Proofs.Rii283.WaveAlgebra
public import CriticalCollapse.Proofs.Rii283.DifferenceRegularity
public import CriticalCollapse.Proofs.Rii283.ChartWave

@[expose] public section

namespace CriticalCollapse.Rii283

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): the exact wave equation for the source difference φ−φ_a,
conditional on the source's nonzero-radius typing fact (supplied here as `hr`),
with literal F_a, Err, and κ, in both source charts. Approximate-field regularity
is derived from its integrated source definition and C¹ trace data; the actual
solution regularity and all derivatives are within Region II. -/
theorem differenceEquationPsi_of_inputs (n : ℕ) (hn : 4 ≤ n) (c Λ uIn : ℝ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (huIn : uIn < 0)
    (Ω2 r φ : ℝ × ℝ → ℝ) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφC : ContDiffOn ℝ 1 φC (Ico uIn 0))
    (hSol : IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ)
    (hr : ∀ p ∈ regionII c Λ uIn, r p ≠ 0) :
    let R := regionII c Λ uIn
    let P := regionIIV n c Λ uIn
    let w := Eiib299.chartW n
    let φa := CriticalCollapse.phiA c Λ θC φC
    let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
    let ψV : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let Err : ℝ × ℝ → ℝ := fun q =>
      -Fa q - ((r q)⁻¹ * partialU R r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV R φ q -
        ((r q)⁻¹ * partialV R r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU R φ q
    (∀ p ∈ R,
      2 * partialU R (partialV R ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ p +
        (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R ψ p = Err p) ∧
    (∀ q ∈ P,
      2 * partialU P (partialV P ψV) q - |q.1|⁻¹ * partialV P ψV q +
        (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * n - 1) + kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) *
          partialU P ψV q = 2 * (n : ℝ) * |q.2| ^ (2 * n - 1) * Err (w q)) := by
  intro R P w φa ψ ψV Fa Err
  have hn1 : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c ^ 2 := hc ▸ div_pos (by linarith) (by positivity)
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hc0
  obtain ⟨hφa, hφav⟩ := differenceEquationPsi_approximate_regularity hn hcn hc hΛ huIn θC φC hθ hφC
  have Huv : ∀ p ∈ R,
      2 * partialU R (partialV R ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ p +
        (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R ψ p = Err p := by
    intro p hp
    exact differenceEquationPsi_uv hSol hφa hφav hp (hr p hp)
  refine ⟨Huv, ?_⟩
  have hP : UniqueDiffOn ℝ P := regionIIV_uniqueDiffOn hn hc hΛ
  have hneg : ∀ q ∈ P, q.2 < 0 :=
    fun q hq => ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hmap : MapsTo w P R := by
    rintro q ⟨p, hp, rfl⟩
    simpa only [w, Eiib299.chartW, SmallB151.negPow_coordV hn1 hp.2.2.2.le] using hp
  have hdφ : DifferentiableOn ℝ φ R := hSol.2.2.2.2.1.differentiableOn (by norm_num)
  have hdφa : DifferentiableOn ℝ φa R := hφa.differentiableOn (by norm_num)
  have hdψ : DifferentiableOn ℝ ψ R := fun p hp => (hdφ p hp).sub (hdφa p hp)
  have hψvEq : EqOn (partialV R ψ) (fun p => partialV R φ p - partialV R φa p) R := by
    intro p hp
    exact partialV_sub (hSol.2.1 p hp) (hdφ p hp) (hdφa p hp)
  have hφv : ContDiffOn ℝ 1 (partialV R φ) R := contDiffOn_partialV hSol.2.2.2.2.1 hSol.2.1
  have hψv : ContDiffOn ℝ 1 (partialV R ψ) R := (hφv.sub hφav).congr hψvEq
  intro q hq
  have hp := hmap hq
  have hu0 : q.1 < 0 := hp.2.1
  have hchain := Eiib299.partials_pullback_sub (hP q hq) (hneg q hq) hmap hmap
    (hdφ _ hp) (hdφa _ hp)
  have hU : partialU P ψV q = partialU R ψ (w q) := by
    rw [partialU_sub (hSol.2.1 _ hp) (hdφ _ hp) (hdφa _ hp)]
    exact hchain.1
  have hV : partialV P ψV q =
      (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) * partialV R ψ (w q) := by
    rw [hψvEq hp]
    exact hchain.2
  have hmix : partialU P (partialV P ψV) q =
      (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) * partialU R (partialV R ψ) (w q) :=
    mixed_pullback_chart hP hneg hmap hdψ (hψv.differentiableOn (by norm_num)) hq
  have hcoeff := differenceEquationPsi_chart_coefficient (Λ := Λ) hn hc hu0 (hneg q hq)
  have hru : (-q.1 / 2)⁻¹ * (-(1 / 2)) = -|q.1|⁻¹ := by
    rw [abs_of_neg hu0]
    field_simp
  rw [hmix, hU, hV, ← hcoeff]
  calc
    _ = (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) *
        (2 * partialU R (partialV R ψ) (w q) + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ (w q) +
          (-q.1 / 2)⁻¹ * dvRA c Λ (w q) * partialU R ψ (w q)) := by
      rw [hru]
      dsimp only [w, Eiib299.chartW]
      ring
    _ = _ := congrArg (fun z : ℝ => (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) * z) (Huv (w q) hp)

end CriticalCollapse.Rii283
