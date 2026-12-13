module

public import CriticalCollapse.Proofs.P51x289.Geometry
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section
namespace CriticalCollapse.P51x289
open Set Filter Topology

/-- Local classical C^m convergence in the exterior, as specified in
main-2026-12-04.tex L2288 and P52-GAPS L245–273 (VP-16). Every derivative is
within the compact rectangle; the cutoff precedes the derivative order.
This is the source convergence relation, rather than an estimate bundle. -/
def localCkLimit (m : ℕ) (uIn V₀ : ℝ)
    (fAux : ℝ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∀ j : ℕ, j ≤ m →
    TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (fAux ε) (exteriorAux uIn ε₀ V₀))
      (iteratedFDerivWithin ℝ j f (exteriorAux uIn ε₀ V₀))
      (𝓝[>] (0:ℝ)) (exteriorAux uIn ε₀ V₀)

/-- Graph node P:main-proposition-exterior-region#convergence-and-limit-solution
(L2288): the source local Ck limit is unique pointwise on the full half-open
exterior, including its data edge. -/
theorem localCkLimit_unique {m : ℕ} {uIn V₀ : ℝ}
    {fAux : ℝ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : localCkLimit m uIn V₀ fAux f) (hg : localCkLimit m uIn V₀ fAux g) :
    EqOn f g (exterior uIn V₀) := by
  intro p hp
  have hu : p.1 < 0 := hp.1.2
  have huIn : uIn < 0 := hp.1.1.trans_lt hu
  let ε₀ := -p.1/2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε₀in : ε₀ < -uIn := by dsimp [ε₀]; linarith [hp.1.1]
  have hpK : p ∈ exteriorAux uIn ε₀ V₀ := by
    exact ⟨⟨hp.1.1,by dsimp [ε₀]; linarith⟩,hp.2⟩
  have he := tendsto_nhds_unique ((hf ε₀ hε₀ hε₀in 0 (Nat.zero_le _)).tendsto_at hpK)
    ((hg ε₀ hε₀ hε₀in 0 (Nat.zero_le _)).tendsto_at hpK)
  have hev := congrArg (fun M => M (fun _ : Fin 0 => (0 : ℝ × ℝ))) he
  simpa only [iteratedFDerivWithin_zero_apply] using hev

/-- Graph node P:main-proposition-exterior-region#jet-matching-on-c0
(P52-GAPS C3, L245–273): jet matching does not depend on which classical
local Ck limit witness is chosen. Normal jets use the frozen domain derivative. -/
theorem localCkLimit_jets_congr {m : ℕ} {uIn V₀ : ℝ}
    {fAux : ℝ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : localCkLimit m uIn V₀ fAux f) (hg : localCkLimit m uIn V₀ fAux g) :
    ∀ j : ℕ, EqOn ((partialV (exterior uIn V₀))^[j] f)
      ((partialV (exterior uIn V₀))^[j] g) (exterior uIn V₀) := by
  intro j p hp
  exact Calc.iterate_partialV_congr j (localCkLimit_unique hf hg) hp

/-- Graph node P:main-proposition-exterior-region#convergence-and-limit-solution
(L2288, VP-16): the uniform Cauchy rate passes to the local classical limit,
with exactly the same constant on each compact rectangle. -/
theorem localCkLimit_rate_at {m j : ℕ} {uIn V₀ ε₀ ε χ C : ℝ}
    {fAux : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : localCkLimit m uIn V₀ fAux f) (hε₀ : 0 < ε₀) (hε₀in : ε₀ < -uIn)
    (hj : j ≤ m) (hp : p ∈ exteriorAux uIn ε₀ V₀) (hε : 0 < ε)
    (hCauchy : ∀ δ : ℝ, 0 < δ → δ < ε →
      ‖iteratedFDerivWithin ℝ j (fAux δ) (exteriorAux uIn ε₀ V₀) p-
        iteratedFDerivWithin ℝ j (fAux ε) (exteriorAux uIn ε₀ V₀) p‖ ≤ C*ε^χ) :
    ‖iteratedFDerivWithin ℝ j (fAux ε) (exteriorAux uIn ε₀ V₀) p-
      iteratedFDerivWithin ℝ j f (exteriorAux uIn ε₀ V₀) p‖ ≤ C*ε^χ := by
  have ht := ((hf ε₀ hε₀ hε₀in j hj).tendsto_at hp).sub_const
    (iteratedFDerivWithin ℝ j (fAux ε) (exteriorAux uIn ε₀ V₀) p)
  have hb : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ‖iteratedFDerivWithin ℝ j (fAux δ) (exteriorAux uIn ε₀ V₀) p-
        iteratedFDerivWithin ℝ j (fAux ε) (exteriorAux uIn ε₀ V₀) p‖ ≤ C*ε^χ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    exact hCauchy δ hδ hδε
  have hh := le_of_tendsto ht.norm hb
  simpa only [norm_sub_rev] using hh

end CriticalCollapse.P51x289
