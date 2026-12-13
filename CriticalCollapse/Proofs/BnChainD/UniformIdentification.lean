module

public import CriticalCollapse.Proofs.BnChainD.Identification
public import CriticalCollapse.Proofs.BnChainD.JetCongruence
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/-- Graph node BNC-06: the
subsequence-of-every-subsequence argument applies to ACTUAL uniform
convergence on a fixed compact set, even when early functions on it
are not continuous or bounded. -/
theorem bnc06_uniform_whole_sequence {X E : Type*} [UniformSpace E]
    {Q : Set X} {f : ℕ → X → E} {g : X → E}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      TendstoUniformlyOn (fun n => f (σ (τ n))) g atTop Q) :
    TendstoUniformlyOn f g atTop Q := by
  have hh : Tendsto (fun n => UniformFun.ofFun (fun p : Q => f n p)) atTop
      (𝓝 (UniformFun.ofFun (fun p : Q => g p))) := by
    apply bnc06_whole_sequence
    intro σ hσ
    obtain ⟨τ,hτ,hlim⟩ := h σ hσ
    refine ⟨τ,hτ,?_⟩
    apply UniformFun.tendsto_iff_tendstoUniformly.mpr
    simpa only [Function.comp_def,UniformFun.toFun_ofFun] using
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hlim
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  simpa only [Function.comp_def,UniformFun.toFun_ofFun] using
    UniformFun.tendsto_iff_tendstoUniformly.mp hh

/-- Graph node BNC-06: identify every
source class-K limit on the WHOLE closed polygon by landed BNC-04,
and deduce whole-sequence compact C2 convergence of ALL three fields'
actual ambient jets. The named BNC-05 input retains ALL clauses:
subsequence, actual closed model class, C2 regularity, compact C2
convergence, uniform C2 size and C2,1 bound, both lower bounds,
centre conditions including vertex, and prescribed CLOSED top trace. -/
theorem bnc06_of_classK_compactness {Λ a u X C m c : ℝ} {L : NNReal}
    (hΛ : Λ < 0) (hu : a < u) (hu0 : u < 0) (hX : u < X) (hc : 0 < c)
    {datum : ℝ → ℝ} (hdatum : ContDiffOn ℝ (⊤ : ℕ∞) datum (Icc a u))
    {D : ℕ → Set (ℝ × ℝ)} {f : ℕ → Fin 3 → ℝ × ℝ → ℝ}
    {base : Fin 3 → ℝ × ℝ → ℝ} {top : ℝ → Fin 3 → ℝ}
    (hbase : IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (base 0) (base 1) (base 2))
    (hbasePos : ∀ p ∈ bnc04Domain a u X, 0 < partialV (bnc04Domain a u X) (base 1) p)
    (hbaseCentre : ∀ p ∈ bnc04Domain a u X ∩ centerLine,
      base 1 p = 0 ∧ partialV (bnc04Domain a u X) (base 1) p = 1/2 ∧
        base 0 p = 1 ∧ base 2 p = datum p.1)
    (hbaseTop : ∀ j, ∀ ξ ∈ Icc u X, base j (u,ξ) = top ξ j)
    (hBnc05 : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono τ ∧
      IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) (bnc04Domain a u X)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn (fun n p => bnc05Jet (D (σ (τ n))) (f (σ (τ n)) j) p)
          (bnc05Jet (bnc04Domain a u X) (g j)) atTop Q) ∧
      (∀ j, ∀ p ∈ bnc04Domain a u X, ‖bnc05Jet (bnc04Domain a u X) (g j) p‖ ≤ C) ∧
      (∀ j, LipschitzOnWith L (iteratedFDerivWithin ℝ 2 (g j) (bnc04Domain a u X))
        (bnc04Domain a u X)) ∧
      (∀ p ∈ bnc04Domain a u X, m ≤ g 0 p ∧ c ≤ partialV (bnc04Domain a u X) (g 1) p) ∧
      (∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p = 0 ∧ partialV (bnc04Domain a u X) (g 1) p = 1/2 ∧
          g 0 p = 1 ∧ g 2 p = datum p.1) ∧
      ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ) = top ξ j) :
    (∀ g : Fin 3 → ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2) →
      (∀ p ∈ bnc04Domain a u X, 0 < partialV (bnc04Domain a u X) (g 1) p) →
      (∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p = 0 ∧ partialV (bnc04Domain a u X) (g 1) p = 1/2 ∧
          g 0 p = 1 ∧ g 2 p = datum p.1) →
      (∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ) = top ξ j) →
      ∀ j, EqOn (g j) (base j) (bnc04Domain a u X)) ∧
    ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
      ∀ j, TendstoUniformlyOn (fun n p => bnc05Jet (D n) (f n j) p)
        (bnc05Jet (bnc04Domain a u X) (base j)) atTop Q := by
  have identify (g : Fin 3 → ℝ × ℝ → ℝ)
      (hg : IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2))
      (hgpos : ∀ p ∈ bnc04Domain a u X, 0 < partialV (bnc04Domain a u X) (g 1) p)
      (hgcentre : ∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p = 0 ∧ partialV (bnc04Domain a u X) (g 1) p = 1/2 ∧
          g 0 p = 1 ∧ g 2 p = datum p.1)
      (hgtop : ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ) = top ξ j) :
      ∀ j, EqOn (g j) (base j) (bnc04Domain a u X) := by
    have hh := bnc06_limit_identification hΛ hu hu0 hX hdatum hg hbase hgpos hbasePos
      hgcentre hbaseCentre (fun ξ hξ =>
        ⟨(hgtop 0 ξ hξ).trans (hbaseTop 0 ξ hξ).symm,
          (hgtop 1 ξ hξ).trans (hbaseTop 1 ξ hξ).symm,
          (hgtop 2 ξ hξ).trans (hbaseTop 2 ξ hξ).symm⟩)
    intro j
    fin_cases j
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  refine ⟨identify,?_⟩
  intro Q hQ hQS j
  apply bnc06_uniform_whole_sequence
  intro σ hσ
  obtain ⟨τ,g,hτ,hg,_,hl,_,_,hlo,hcen,htop⟩ := hBnc05 σ hσ
  have he := identify g hg (fun p hp => hc.trans_le (hlo p hp).2) hcen htop
  refine ⟨τ,hτ,(hl Q hQ hQS j).congr_right ?_⟩
  intro p hp
  exact bnc05_jet_congr (he j) ⟨(hQS hp).1,(hQS hp).2.1.le,(hQS hp).2.2.1,(hQS hp).2.2.2.le⟩

end CriticalCollapse.BnChainD
