module

public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
public import CriticalCollapse.Proofs.Prio1.C0
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.BdFam.Landed
open Set

/-- Graph node BD-NPHI, source-to-closed-chart calculus.
First and mixed frozen derivatives agree on a uniquely differentiable
source subset when the scalar fields agree there. -/
theorem scalar_derivatives_restrict {P D : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} (hPD : P ⊆ D) (hP : UniqueDiffOn ℝ P)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (heq : EqOn f g P) :
    EqOn (partialV D f) (partialV P g) P ∧
      EqOn (partialU D (partialV D f)) (partialU P (partialV P g)) P := by
  have hV : EqOn (partialV P g) (partialV D f) P := by
    intro p hp
    rw [← DoubleNull.partialV_congr heq hp]
    exact Model2.partialV_subset hPD hP hp
      ((hf.differentiableOn (by norm_num)) p (hPD hp))
  refine ⟨hV.symm, ?_⟩
  intro p hp
  rw [DoubleNull.partialU_congr hV hp]
  exact (Model2.partialU_subset hPD hP hp
    (((DoubleNull.contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num)) p (hPD hp))).symm

/-- Graph nodes BD-NPHI and BD-GBAR, dense-chart calculus.
An inequality between continuous fields persists on a chart contained
in the closure of the source region. -/
theorem le_on_closed_chart {P D : Set (ℝ × ℝ)} {f b : ℝ × ℝ → ℝ}
    (hPD : P ⊆ D) (hDense : D ⊆ closure P)
    (hf : ContinuousOn f D) (hb : ContinuousOn b D)
    (h : ∀ p ∈ P, f p ≤ b p) : ∀ p ∈ D, f p ≤ b p := by
  intro p hp
  exact ContinuousWithinAt.closure_le (hDense hp)
    ((hf p hp).mono hPD) ((hb p hp).mono hPD) h

/-- Graph nodes BD-NPHI and BD-GBAR, extension of source inequalities.
A bound on the source region extends to its closed chart by continuity;
no quantitative endpoint estimate is assumed. -/
theorem bound_on_closed_chart {P D : Set (ℝ × ℝ)} {f b : ℝ × ℝ → ℝ}
    (hPD : P ⊆ D) (hDense : D ⊆ closure P)
    (hf : ContinuousOn f D) (hb : ContinuousOn b D)
    (h : ∀ p ∈ P, |f p| ≤ b p) : ∀ p ∈ D, |f p| ≤ b p := by
  exact le_on_closed_chart hPD hDense hf.abs hb h

/-- Graph node BD-NPHI (P65-BONDI-DIFFS section 2.6): import the landed
full first-scalar-derivative theorem and transfer its two bounds to a closed
chart. The curve-data constant A is a standing universal parameter before
U and B. Equalities identify undifferentiated source fields only; derivative
restriction and endpoint inequalities are proved internally. -/
theorem backgroundScalar_closed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ B > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω2 r φ → HasCenterData S (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ),
      P ⊆ D → D ⊆ closure P → UniqueDiffOn ℝ D →
      ContDiffOn ℝ 2 F D → EqOn F (fun p => φ (Eiib299.chartW n p)) P →
      (∀ p ∈ D, p.1 ≠ 0) → ∀ p ∈ D,
        |partialV D F p| ≤
          B * (|p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |partialU D (partialV D F) p| ≤ B *
          (|p.2| ^ (n - 1) * |p.1| ^ (-3 / 2 : ℝ) + |p.1| ^ (c ^ 2)) := by
  obtain ⟨U,hU,B,hB,H⟩ := RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,B,hB,?_⟩
  intro c hc uIn huIn Ω2 r φ S hSol hData hCurve P D F hPD hDense hD hF heq hu
  have hSource := (H c hc uIn huIn Ω2 r φ hSol hData hCurve).2.1
  have hRestrict := scalar_derivatives_restrict hPD
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1 hD hF heq
  have hV : ContinuousOn (partialV D F) D := (DoubleNull.contDiffOn_partialV (n := 1) hF hD).continuousOn
  have hUV : ContinuousOn (partialU D (partialV D F)) D :=
    (DoubleNull.contDiffOn_partialU (n := 0) (DoubleNull.contDiffOn_partialV (n := 1) hF hD) hD).continuousOn
  have hWeight (s t : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ => B * (|p.2| ^ (n - 1) * |p.1| ^ s + |p.1| ^ t)) D := by
    have hp (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a) D :=
      continuous_fst.continuousOn.abs.rpow_const (fun p hp => Or.inl (abs_ne_zero.mpr (hu p hp)))
    exact continuousOn_const.mul
      (((continuous_snd.continuousOn.abs.pow (n - 1)).mul (hp s)).add (hp t))
  have hexp : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have h1 := bound_on_closed_chart hPD hDense hV (hWeight (-1 / 2) (c ^ 2 + 1)) (by
    intro p hp
    rw [hRestrict.1 hp]
    simpa only [hexp, Real.rpow_natCast, neg_div] using (hSource p hp).1)
  have h2 := bound_on_closed_chart hPD hDense hUV (hWeight (-3 / 2) (c ^ 2)) (by
    intro p hp
    rw [hRestrict.2 hp]
    simpa only [hexp, Real.rpow_natCast, neg_div] using (hSource p hp).2)
  exact fun p hp => ⟨h1 p hp,h2 p hp⟩

/-- Graph node BD-GBAR (P65-BONDI-DIFFS section 2.5): the radius and
lapse rows follow on the closed chart from the landed complete source C0
export. A is the standing curve-data parameter. No source estimate or
endpoint bound is an extra hypothesis of this bridge. -/
theorem backgroundC0_closed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ B > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω2 r φ → HasCenterData S (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (O R : ℝ × ℝ → ℝ),
      P ⊆ D → D ⊆ closure P → ContinuousOn O D → ContinuousOn R D →
      EqOn O (fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)) P →
      EqOn R (fun p => r (Eiib299.chartW n p)) P → ∀ p ∈ D,
        |p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧
        B⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ B * |p.1| ^ (c ^ 2) := by
  obtain ⟨U,hU,B,hB,H⟩ := RiiOwnerB.c0EstimatesII_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,B,hB,?_⟩
  intro c hc uIn huIn Ω2 r φ S hSol hData hCurve P D O R hPD hDense hO hR eO eR
  have H0 := (H c hc uIn huIn Ω2 r φ hSol hData hCurve).2.1
  have hw : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2)) D :=
    continuous_fst.continuousOn.abs.rpow_const (fun _ _ => Or.inr (sq_nonneg c))
  have hlow := le_on_closed_chart hPD hDense
    (continuous_fst.continuousOn.abs.div_const 4) hR (by
      intro p hp
      rw [eR hp]
      exact (H0 p hp).1.1)
  have hupp := le_on_closed_chart hPD hDense hR continuous_fst.continuousOn.abs (by
      intro p hp
      rw [eR hp]
      exact (H0 p hp).1.2)
  have hOlow : ∀ p ∈ D, B⁻¹ * |p.1| ^ (c ^ 2) ≤ O p := le_on_closed_chart hPD hDense (continuousOn_const.mul hw) hO (by
      intro p hp
      rw [eO hp]
      exact (H0 p hp).2.2.2.1)
  have hOupp : ∀ p ∈ D, O p ≤ B * |p.1| ^ (c ^ 2) := le_on_closed_chart hPD hDense hO (continuousOn_const.mul hw) (by
      intro p hp
      rw [eO hp]
      exact (H0 p hp).2.2.2.2)
  exact fun p hp => ⟨hlow p hp,hupp p hp,hOlow p hp,hOupp p hp⟩

end CriticalCollapse.BdFam.Landed
