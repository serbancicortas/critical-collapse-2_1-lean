module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set GammaCe

/-- Graph node BNASM-C0, Region-I coordinate transfer
: equality of
radius traces on one closed interval implies covariance of the original
within-domain outgoing partials at every point, including both endpoints. -/
theorem bnasmC0_closed_cone_covariance {A B u : ℝ} (hAB : A < B)
    {D DV : Set (ℝ × ℝ)} {r rV : ℝ × ℝ → ℝ}
    {chart jacobian : ℝ → ℝ}
    (hcone : ∀ V ∈ Icc A B, (u,chart V) ∈ D)
    (hconeV : ∀ V ∈ Icc A B, (u,V) ∈ DV)
    (hr : ∀ V ∈ Icc A B, DifferentiableWithinAt ℝ r D (u,chart V))
    (hrV : ∀ V ∈ Icc A B, DifferentiableWithinAt ℝ rV DV (u,V))
    (hchart : ∀ V ∈ Icc A B, HasDerivAt chart (jacobian V) V)
    (hdata : ∀ V ∈ Icc A B, rV (u,V)=r (u,chart V)) :
    ∀ V ∈ Icc A B,
      partialV DV rV (u,V)=jacobian V*partialV D r (u,chart V) := by
  intro V hV
  have hp : HasDerivWithinAt (fun y => ((u,chart y) : ℝ × ℝ)) (0,jacobian V)
      (Icc A B) V :=
    (hasDerivWithinAt_const V (Icc A B) u).prodMk (hchart V hV).hasDerivWithinAt
  have hc := (hr V hV).hasFDerivWithinAt.comp_hasDerivWithinAt V hp hcone
  have he : fderivWithin ℝ r D (u,chart V) (0,jacobian V)=
      jacobian V*partialV D r (u,chart V) := by
    simpa [partialV] using
      (fderivWithin ℝ r D (u,chart V)).map_smul (jacobian V) ((0,1) : ℝ × ℝ)
  rw [he] at hc
  have hV' := GammaCe.trace_hasDerivWithinAt hconeV (hrV V hV)
  exact (uniqueDiffOn_Icc hAB V hV).eq_deriv _ hV' (hc.congr_of_mem hdata hV)

/-- Graph node BNASM-C0, explicit common-compact Region-I coefficient
: on a fixed
negative V range the actual polynomial dv/dV is bounded below by its
value at the right endpoint. This uses the source chart, with no assumed
positive minimum and no moving-range infimum. -/
theorem bnasmC0_regionI_chart_minimum {n : ℕ} (hn : 1 ≤ n)
    {B : ℝ} (hB : B < 0) :
    0 < outgoingJacobian n B/4 ∧
    ∀ V : ℝ, V ≤ B → outgoingJacobian n B ≤ outgoingJacobian n V := by
  refine ⟨div_pos (outgoingJacobian_pos hn hB) (by norm_num),?_⟩
  intro V hV
  unfold outgoingJacobian
  gcongr
  exact (neg_pos.mpr hB).le

/-- Graph node BNASM-C0, actual fixed-cone Region-I bound
: RR-P's common
negative compact containment and the native lower row 1/4 imply one
explicit positive V-derivative bound before every epsilon. Covariance is
derived from the actual source radius identity on the closed cone, rather
than postulated. This analytic application still requires the full regional
predecessors when used for the manuscript family. -/
theorem bnasmC0_regionI_on_fixed_cone {n : ℕ} (hn : 1 ≤ n)
    {B uIn : ℝ} (hB : B < 0)
    {E : Set ℝ} {K : ℝ → Set ℝ} {lo hi : ℝ → ℝ}
    {D DV : ℝ → Set (ℝ × ℝ)} {r rV : ℝ → ℝ × ℝ → ℝ}
    (hwidth : ∀ ε ∈ E, lo ε < hi ε)
    (hcompact : ∀ ε ∈ E, hi ε ≤ B)
    (hK : ∀ ε ∈ E, K ε ⊆ Icc (lo ε) (hi ε))
    (hcone : ∀ ε ∈ E, ∀ V ∈ Icc (lo ε) (hi ε),
      (uIn,inverseOutgoingChart n V) ∈ D ε)
    (hconeV : ∀ ε ∈ E, ∀ V ∈ Icc (lo ε) (hi ε), (uIn,V) ∈ DV ε)
    (hr : ∀ ε ∈ E, ∀ V ∈ Icc (lo ε) (hi ε),
      DifferentiableWithinAt ℝ (r ε) (D ε) (uIn,inverseOutgoingChart n V))
    (hrV : ∀ ε ∈ E, ∀ V ∈ Icc (lo ε) (hi ε),
      DifferentiableWithinAt ℝ (rV ε) (DV ε) (uIn,V))
    (hdata : ∀ ε ∈ E, ∀ V ∈ Icc (lo ε) (hi ε),
      rV ε (uIn,V)=r ε (uIn,inverseOutgoingChart n V))
    (hlower : ∀ ε ∈ E, ∀ V ∈ K ε,
      (1/4:ℝ) ≤ partialV (D ε) (r ε) (uIn,inverseOutgoingChart n V)) :
    0 < outgoingJacobian n B/4 ∧
    ∀ ε ∈ E, ∀ V ∈ K ε,
      outgoingJacobian n B/4 ≤ partialV (DV ε) (rV ε) (uIn,V) := by
  obtain ⟨hc,hJ⟩ := bnasmC0_regionI_chart_minimum hn hB
  refine ⟨hc,?_⟩
  intro ε hε V hV
  have hv := hK ε hε hV
  rw [bnasmC0_closed_cone_covariance (hwidth ε hε) (hcone ε hε) (hconeV ε hε)
    (hr ε hε) (hrV ε hε) (fun W _ => inverseOutgoingChart_hasDerivAt n W)
    (hdata ε hε) V hv]
  calc
    outgoingJacobian n B/4 = outgoingJacobian n B*(1/4) := by ring
    _ ≤ outgoingJacobian n V*(1/4) := mul_le_mul_of_nonneg_right (hJ V (hv.2.trans (hcompact ε hε))) (by norm_num)
    _ ≤ outgoingJacobian n V*partialV (D ε) (r ε) (uIn,inverseOutgoingChart n V) :=
      mul_le_mul_of_nonneg_left (hlower ε hε V hV)
        (outgoingJacobian_pos hn ((hv.2.trans (hcompact ε hε)).trans_lt hB)).le

end CriticalCollapse.BnChainA
