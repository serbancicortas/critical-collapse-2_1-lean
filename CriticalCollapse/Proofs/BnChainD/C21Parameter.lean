module

public import CriticalCollapse.Proofs.BnChainD.C21Sequence
public import CriticalCollapse.Proofs.BnChainD.NormContinuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14 YClass

/-- Graph node BN-19: the complete
class-K route gives the literal epsilon-parameter C2 norm limit.
The uniform constants are fixed on the SOURCE window J0 before any
sequence is chosen; the centre datum is the actual logarithmic datum.
All compactness, equation/trace passage, uniqueness, inverse and
composition steps are proved here. Applying the argument requires supplying the full analytic family inputs. -/
theorem bn19_c21_parameter {Λ a rIn μ C m c εFam ε₀ q : ℝ}
    (hΛ : Λ < 0) (hrIn : 0 < rIn) (hμ : 0 < μ) (hC : 0 ≤ C) (hm : 0 < m) (hc : 0 < c)
    (hε₀ : ε₀ ∈ Ioo 0 εFam)
    {u X : ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ} {top : ℝ → ℝ → Fin 3 → ℝ}
    (hgeom : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), a < u ε ∧ u ε < X ε)
    (hneg : u ε₀ < 0)
    (hu : ContinuousOn u (Icc (ε₀/2) ((ε₀+εFam)/2)))
    (hX : ContinuousOn X (Icc (ε₀/2) ((ε₀+εFam)/2)))
    (hsol : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2),
      IsDoubleNullSolution 3 Λ (bnc04Domain a (u ε) (X ε)) (f ε 0) (f ε 1) (f ε 2))
    (hbound : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), ∀ j,
      JetDist 3 (bnc04Domain a (u ε) (X ε)) (f ε j) (fun _ => 0) C)
    (hlower : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), ∀ p ∈ bnc04Domain a (u ε) (X ε),
      m ≤ f ε 0 p ∧ c ≤ partialV (bnc04Domain a (u ε) (X ε)) (f ε 1) p)
    (hcentre : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), ∀ t ∈ Icc a (u ε),
      f ε 1 (t,t) = 0 ∧ partialV (bnc04Domain a (u ε) (X ε)) (f ε 1) (t,t) = 1/2 ∧
      f ε 0 (t,t) = 1 ∧ f ε 2 (t,t) = (1-ε)*(-q*Real.log (-t)))
    (htrace : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), ∀ j, ∀ ξ ∈ Icc (u ε) (X ε),
      f ε j (u ε,ξ) = top ε ξ j)
    (htop : ∀ j, ∀ ξ ∈ Ioo (u ε₀) (X ε₀),
      ContinuousWithinAt (fun ε => top ε ξ j) (Icc (ε₀/2) ((ε₀+εFam)/2)) ε₀)
    (hmargin : ∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), rIn+μ ≤ f ε 1 (a,X ε)) :
    Tendsto (fun ε => ckNorm 2 rIn
      ((fun ρ => f ε 2 (a,Function.invFunOn (fun ξ => f ε 1 (a,ξ)) (Icc a (X ε)) ρ))-
       (fun ρ => f ε₀ 2 (a,Function.invFunOn (fun ξ => f ε₀ 1 (a,ξ)) (Icc a (X ε₀)) ρ))))
      (𝓝[Ioo 0 εFam] ε₀) (𝓝 0) := by
  have hmem : ε₀ ∈ Icc (ε₀/2) ((ε₀+εFam)/2) := by
    constructor <;> linarith [hε₀.1,hε₀.2]
  have hdatum : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (1-ε₀)*(-q*Real.log (-t)))
      (Icc a (u ε₀)) := by
    have hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.log (-t)) (Icc a (u ε₀)) :=
      contDiffOn_id.neg.log (fun t ht => ne_of_gt (by
        change -t > 0
        linarith [ht.2]))
    exact contDiffOn_const.mul (contDiffOn_const.mul hh)
  apply bn19_norm_continuity hε₀
  intro ε hε hlim
  have hwithin : Tendsto ε atTop (𝓝[Icc (ε₀/2) ((ε₀+εFam)/2)] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hε⟩
  exact bn19_c21_sequence (E := ↥(Icc (ε₀/2) ((ε₀+εFam)/2)))
    (u := fun i => u i.val) (X := fun i => X i.val) (f := fun i => f i.val)
    (datum := fun i t => (1-i.val)*(-q*Real.log (-t))) (top := fun i => top i.val)
    (e := fun n => ⟨ε n,hε n⟩) (e₀ := ⟨ε₀,hmem⟩)
    hΛ hrIn hμ hC hm hc (fun i => hgeom i.val i.property) hneg
    ((hu ε₀ hmem).tendsto.comp hwithin) ((hX ε₀ hmem).tendsto.comp hwithin)
    (fun i => hsol i.val i.property) (fun i => hbound i.val i.property)
    (fun i => hlower i.val i.property) (fun i => hcentre i.val i.property)
    (fun t _ => ((tendsto_const_nhds.sub hlim).mul_const (-q*Real.log (-t)))) hdatum
    (fun i => htrace i.val i.property)
    (fun j ξ hξ => (htop j ξ hξ).tendsto.comp hwithin)
    (fun i => hmargin i.val i.property)

end CriticalCollapse.BnChainD
