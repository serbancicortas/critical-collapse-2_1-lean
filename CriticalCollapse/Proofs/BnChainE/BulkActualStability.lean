module

public import CriticalCollapse.Proofs.BnChainE.BulkNorm

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set

/-- The source incoming jet U=(X_u,X_uu),
. -/
noncomputable def bndU (D : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (bndPartial D (1,0) X p,bndPartial D (1,0) (bndPartial D (1,0) X) p)

/-- The source outgoing jet V=(X_xi,X_xixi),
. -/
noncomputable def bndV (D : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (bndPartial D (0,1) X p,bndPartial D (0,1) (bndPartial D (0,1) X) p)

/-- Graph node BND-BULK, linear coordinate changes commute with
the within-domain jets. -/
theorem bndBulk_partial_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (A : E →L[ℝ] F) (v : ℝ × ℝ) (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) :
    bndPartial D v (fun q => A (f q)) p = A (bndPartial D v f p) := by
  have h := (A.hasFDerivAt.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt).fderivWithin hD
  simpa only [Function.comp_def,bndPartial,ContinuousLinearMap.comp_apply] using
    congrArg (fun B : (ℝ × ℝ) →L[ℝ] F => B v) h

/-- Graph node BND-BULK, within-domain derivatives of the
source jet differences. -/
theorem bndBulk_partial_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (v : ℝ × ℝ) (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    bndPartial D v (fun q => f q-g q) p = bndPartial D v f p-bndPartial D v g p := by
  simp only [bndPartial,fderivWithin_fun_sub hD hf hg,sub_apply]

/-- Graph node BND-BULK, actual frozen-solution stability
. The Lipschitz constant is chosen
from the fixed reference bounds before the moving polygon,
the competing solution and beta. The conclusion is the exact l1 bound 6 beta exp(A T0).
The candidate radius lower bound r0/2 is produced inside the
bootstrap, and all directional inequalities come from the frozen
PDE. The near/top boundary errors remain the analytic source
inputs to be instantiated from the complete NC and DATA exports. -/
theorem bndBulk_frozen_stability
    {Λ r₀ R₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ L ≥ 0, ∀ (uBase uL uTop Xtop δ : ℝ), uBase ≤ uL → 0 ≤ δ →
      ∀ (Ω₀ rref φ₀ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ (bndBulkDomain uL uTop Xtop δ) Ω₀ rref φ₀ →
      bndBulkDomain uL uTop Xtop δ ⊆ closure (interior (bndBulkDomain uL uTop Xtop δ)) →
      (∀ p ∈ bndBulkDomain uL uTop Xtop δ,
        r₀ ≤ rref p ∧ ‖bndJet (bndBulkDomain uL uTop Xtop δ) (bndField Ω₀ rref φ₀) p‖ ≤ R₀) →
      ∀ (Ω r φ : ℝ × ℝ → ℝ) (β : ℝ), 0 ≤ β →
      IsDoubleNullSolution 3 Λ (bndBulkDomain uL uTop Xtop δ) Ω r φ →
      (∀ p ∈ bndBulkDomain uL uTop Xtop δ, 0 < r p) →
      (∀ p ∈ bndBulkDomain uL uTop Xtop δ, p.2=p.1+δ/2 →
        bndJetError (bndJet (bndBulkDomain uL uTop Xtop δ) (bndField Ω r φ) p)
          (bndJet (bndBulkDomain uL uTop Xtop δ) (bndField Ω₀ rref φ₀) p) ≤ β) →
      (∀ p ∈ bndBulkDomain uL uTop Xtop δ, p.1=uTop →
        ‖bndL1PairEquiv (bndV (bndBulkDomain uL uTop Xtop δ) (bndField Ω r φ) p-
          bndV (bndBulkDomain uL uTop Xtop δ) (bndField Ω₀ rref φ₀) p)‖ ≤ β) →
      6*β*Real.exp ((2*(2*L+1))*((uTop-uBase)+(Xtop-uBase))) ≤ min 1 (r₀/2)/2 →
      ∀ p ∈ bndBulkDomain uL uTop Xtop δ,
        bndJetError (bndJet (bndBulkDomain uL uTop Xtop δ) (bndField Ω r φ) p)
          (bndJet (bndBulkDomain uL uTop Xtop δ) (bndField Ω₀ rref φ₀) p) ≤
            6*β*Real.exp ((2*(2*L+1))*((uTop-uBase)+(Xtop-uBase))) := by
  obtain ⟨L,hL,hLip⟩ := bndBulk_l1_lipschitz (Λ := Λ) (R₀ := R₀) hr₀
  refine ⟨L,hL,?_⟩
  intro uBase uL uTop Xtop δ hbase hδ Ω₀ rref φ₀ hs₀ hcl hreference
  let D := bndBulkDomain uL uTop Xtop δ
  intro Ω r φ β hβ hs hr hboundary htop hsmall
  let X := bndField Ω r φ
  let X₀ := bndField Ω₀ rref φ₀
  let W := bndJet D X
  let W₀ := bndJet D X₀
  let dX := fun p => bndL1FieldEquiv (X p-X₀ p)
  let dU := fun p => bndL1PairEquiv (bndU D X p-bndU D X₀ p)
  let dV := fun p => bndL1PairEquiv (bndV D X p-bndV D X₀ p)
  have hD := hs.2.1
  have hrref : ∀ p ∈ D, 0 < rref p := fun p hp => hr₀.trans_le (hreference p hp).1
  have hX := (bndBulk_field_wave hs hr).1
  have hX₀ := (bndBulk_field_wave hs₀ hrref).1
  have jetreg (f : ℝ × ℝ → ℝ × ℝ × ℝ) (hf : ContDiffOn ℝ 3 f D) :
      ContDiffOn ℝ 1 (bndU D f) D ∧ ContDiffOn ℝ 1 (bndV D f) D := by
    have hu : ContDiffOn ℝ 2 (bndPartial D (1,0) f) D := bndBulk_partial_regular (1,0) hD hf
    have hv : ContDiffOn ℝ 2 (bndPartial D (0,1) f) D := bndBulk_partial_regular (0,1) hD hf
    exact ⟨(hu.of_le (by norm_num)).prodMk (bndBulk_partial_regular (1,0) hD hu),
      (hv.of_le (by norm_num)).prodMk (bndBulk_partial_regular (0,1) hD hv)⟩
  have hU := (jetreg X hX).1
  have hV := (jetreg X hX).2
  have hU₀ := (jetreg X₀ hX₀).1
  have hV₀ := (jetreg X₀ hX₀).2
  have hdX : ContDiffOn ℝ 1 dX D :=
    bndL1FieldEquiv.contDiff.comp_contDiffOn ((hX.of_le (by norm_num)).sub (hX₀.of_le (by norm_num)))
  have hdU : ContDiffOn ℝ 1 dU D := bndL1PairEquiv.contDiff.comp_contDiffOn (hU.sub hU₀)
  have hdV : ContDiffOn ℝ 1 dV D := bndL1PairEquiv.contDiff.comp_contDiffOn (hV.sub hV₀)
  have hsys : ∀ p ∈ D, bndPartial D (0,1) (bndU D X) p = bndBulkGU Λ (W p) ∧
      bndPartial D (1,0) (bndV D X) p = bndBulkGV Λ (W p) :=
    bndBulk_solution_system hs hcl hr
  have hsys₀ : ∀ p ∈ D, bndPartial D (0,1) (bndU D X₀) p = bndBulkGU Λ (W₀ p) ∧
      bndPartial D (1,0) (bndV D X₀) p = bndBulkGV Λ (W₀ p) :=
    bndBulk_solution_system hs₀ hcl hrref
  apply bndBulk_from_directional_system (dX := dX) (dU := dU) (dV := dV)
    hbase hδ hL hβ (lt_min (by norm_num) (by positivity)) hdX hdU hdV hboundary htop
    (hsmall := hsmall)
  intro p hp he
  change bndJetError (W p) (W₀ p) ≤ min 1 (r₀/2) at he
  have hrad := (bndBulk_error_dominates (W p) (W₀ p)).2.trans he
  have hnorm := (bndBulk_error_dominates (W p) (W₀ p)).1.trans he
  have hK₀ : r₀/2 ≤ (W₀ p).1.1 ∧ ‖W₀ p‖ ≤ R₀+1 :=
    ⟨by change r₀/2 ≤ rref p; linarith [(hreference p hp).1],by linarith [(hreference p hp).2]⟩
  have hK : r₀/2 ≤ (W p).1.1 ∧ ‖W p‖ ≤ R₀+1 := by
    constructor
    · have hdiff := (abs_le.mp hrad).1
      have hκ := min_le_right (1:ℝ) (r₀/2)
      change r₀/2 ≤ r p
      change -(min 1 (r₀/2)) ≤ r p-rref p at hdiff
      linarith [(hreference p hp).1]
    · have htriangle : ‖W p‖ ≤ ‖W p-W₀ p‖+‖W₀ p‖ := by
        simpa only [sub_add_cancel] using norm_add_le (W p-W₀ p) (W₀ p)
      linarith [(hreference p hp).2,min_le_left (1:ℝ) (r₀/2)]
  have hbounds := hLip (W p) hK (W₀ p) hK₀
  have huEq : bndPartial D (0,1) dU p =
      bndL1PairEquiv (bndBulkGU Λ (W p)-bndBulkGU Λ (W₀ p)) := by
    change bndPartial D (0,1)
      (fun q => bndL1PairEquiv.toContinuousLinearMap (bndU D X q-bndU D X₀ q)) p = _
    rw [bndBulk_partial_linear bndL1PairEquiv.toContinuousLinearMap (0,1) (hD p hp)
      ((hU.sub hU₀).differentiableOn one_ne_zero p hp),
      bndBulk_partial_sub (0,1) (hD p hp) (hU.differentiableOn one_ne_zero p hp)
        (hU₀.differentiableOn one_ne_zero p hp),(hsys p hp).1,(hsys₀ p hp).1]
    rfl
  have hvEq : bndPartial D (1,0) dV p =
      bndL1PairEquiv (bndBulkGV Λ (W p)-bndBulkGV Λ (W₀ p)) := by
    change bndPartial D (1,0)
      (fun q => bndL1PairEquiv.toContinuousLinearMap (bndV D X q-bndV D X₀ q)) p = _
    rw [bndBulk_partial_linear bndL1PairEquiv.toContinuousLinearMap (1,0) (hD p hp)
      ((hV.sub hV₀).differentiableOn one_ne_zero p hp),
      bndBulk_partial_sub (1,0) (hD p hp) (hV.differentiableOn one_ne_zero p hp)
        (hV₀.differentiableOn one_ne_zero p hp),(hsys p hp).2,(hsys₀ p hp).2]
    rfl
  refine ⟨?_,?_,?_⟩
  · change ‖bndPartial D (0,1) dU p‖ ≤ _
    rw [huEq]
    exact hbounds.1
  · change ‖bndPartial D (1,0) dV p‖ ≤ _
    rw [hvEq]
    exact hbounds.2
  · change ‖bndPartial D (0,1) dX p‖ ≤ _
    change ‖bndPartial D (0,1)
      (fun q => bndL1FieldEquiv.toContinuousLinearMap (X q-X₀ q)) p‖ ≤ _
    rw [bndBulk_partial_linear bndL1FieldEquiv.toContinuousLinearMap (0,1) (hD p hp)
      ((hX.sub hX₀).differentiableOn (by norm_num) p hp),
      bndBulk_partial_sub (0,1) (hD p hp) (hX.differentiableOn (by norm_num) p hp)
        (hX₀.differentiableOn (by norm_num) p hp)]
    change ‖bndL1FieldEquiv (bndPartial D (0,1) X p-bndPartial D (0,1) X₀ p)‖ ≤ _
    have hde : ‖dV p‖ =
        ‖bndL1FieldEquiv (bndPartial D (0,1) X p-bndPartial D (0,1) X₀ p)‖+
        ‖bndL1FieldEquiv (bndPartial D (0,1) (bndPartial D (0,1) X) p-
          bndPartial D (0,1) (bndPartial D (0,1) X₀) p)‖ := bndBulk_l1_pair _
    linarith [norm_nonneg (dX p),norm_nonneg (dU p),norm_nonneg
      (bndL1FieldEquiv (bndPartial D (0,1) (bndPartial D (0,1) X) p-
          bndPartial D (0,1) (bndPartial D (0,1) X₀) p))]

end CriticalCollapse.BnChainE
