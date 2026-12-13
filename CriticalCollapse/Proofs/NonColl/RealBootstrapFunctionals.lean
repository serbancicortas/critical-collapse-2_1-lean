module

public import CriticalCollapse.Proofs.NonColl.RealTriangle
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapFunctionals

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300 RiiOwnerA

/-- The four source bootstrap functionals on the real chart. The derivatives
use the fixed ambient solution carriers in the two coordinate systems. -/
noncomputable def realBootstrapQII (c Λ : ℝ) (D Q : Set (ℝ × ℝ))
    (Ω r φ φa : ℝ × ℝ → ℝ) : Fin 4 → (ℝ × ℝ) → ℝ :=
  let m := 1 / (2 * (1 - c ^ 2))
  let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
  let ψ := fun q => φ (w q) - φa (w q)
  let a := fun t => l94VChart m (vCurve c Λ t)
  let b := fun W => uCurve c Λ (inverseVChart m W)
  let V := l94VChart m
  ![fun p => |p.1| ^ (-l94Delta1 (1 - c ^ 2)) *
      ((∫ W in a p.1..V p.2, partialV Q ψ (p.1,W) ^ 2) +
       (∫ t in p.1..b (V p.2), ∫ W in a t..V p.2, |t|⁻¹ * partialV Q ψ (t,W) ^ 2)),
    fun p => |p.1| ^ (-l94Delta2 (1 - c ^ 2)) *
      (∫ t in p.1..b (V p.2), |t| ^ (c ^ 2) * partialU Q ψ (t,V p.2) ^ 2),
    fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)) *
      |Ω p / max (partialV D r p) (1 / 8) - gammaA c Λ p|,
    fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹ * |partialV D r p - dvRA c Λ p|]

/-- The actual scalar error is twice continuously differentiable in the
negative real chart wherever both physical and approximate fields are defined. -/
theorem l94Audit_realChartError {c Λ uIn : ℝ} (hc1 : c ^ 2 < 1)
    {D Q : Set (ℝ × ℝ)} {φ φa : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ D) (hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn)) :
    let m := 1 / (2 * (1 - c ^ 2))
    let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
    MapsTo w Q D → MapsTo w Q (regionII c Λ uIn) →
    (∀ q ∈ Q, q.2 < 0) → ContDiffOn ℝ 2 (fun q => φ (w q) - φa (w q)) Q := by
  intro m w hD hR hneg
  have hm : 0 < m := by dsimp [m]; positivity
  have hw : ContDiffOn ℝ 2 w Q := contDiffOn_fst.prodMk
    ((l94Audit_realChartDiffeomorphism hm 2).contDiffOn_inv.comp contDiffOn_snd hneg)
  exact (hφ.comp hw hD).sub (hφa.comp hw hR)

/-- Continuity of the four actual real bootstrap functionals, including
where the matching curve collapses both energy integration intervals. -/
theorem l94Audit_realBootstrapContinuous {c Λ uIn : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    {D Q S : Set (ℝ × ℝ)} {Ω r φ φa : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hQ : UniqueDiffOn ℝ Q) (hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn))
    (hSD : S ⊆ D) (hS : S ⊆ regionII c Λ uIn)
    (hpast : ∀ p ∈ S, regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) :
    let m := 1 / (2 * (1 - c ^ 2))
    let w := fun q : ℝ × ℝ => (q.1,inverseVChart m q.2)
    let chart := fun p : ℝ × ℝ => (p.1,l94VChart m p.2)
    MapsTo w Q D → MapsTo w Q (regionII c Λ uIn) → (∀ q ∈ Q, q.2 < 0) →
    MapsTo chart S Q → ∀ i, ContinuousOn (realBootstrapQII c Λ D Q Ω r φ φa i) S := by
  intro m w chart hmapD hmapR hneg hSQ
  have hc0 : 0 < c ^ 2 := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  let ψ := fun q => φ (w q) - φa (w q)
  let a := fun t => l94VChart m (vCurve c Λ t)
  let b := fun W => uCurve c Λ (inverseVChart m W)
  let SV := chart '' S
  have hψ : ContDiffOn ℝ 2 ψ Q :=
    l94Audit_realChartError hc1 hSol.2.2.2.2.1 hφa hmapD hmapR hneg
  have hSVQ : SV ⊆ Q := image_subset_iff.mpr hSQ
  have hu (q : ℝ × ℝ) (hq : q ∈ SV) : q.1 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact (hS hp).2.1
  have hchart : Continuous chart := continuous_fst.prodMk
    ((continuous_abs.comp continuous_snd).rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ 1 / (2 * m)))).neg
  have ha : Continuous a := by
    apply ((continuous_abs.rpow_const
      (fun _ => Or.inr (by positivity : 0 ≤ 1 / (2 * m)))).neg).comp
    have he : 0 ≤ 1 + alphaC c / c ^ 2 := by unfold alphaC; positivity
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr he))).neg
  have hb : Continuous b := by
    have he : 0 ≤ c ^ 2 / (c ^ 2 + alphaC c) := by unfold alphaC; positivity
    exact ((continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr he))).neg).comp
      ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 2 * m))).neg)
  have hgeometry (p : ℝ × ℝ) (hp : p ∈ S) :=
    l94Audit_realTriangle hc hc1 hΛ (hS hp)
  have horder : ∀ q ∈ SV, q.1 ≤ b q.2 := by
    rintro q ⟨p,hp,rfl⟩
    exact (hgeometry p hp).1
  have hrow : ∀ q ∈ SV, ∀ t ∈ Icc q.1 (b q.2), a t ≤ q.2 := by
    rintro q ⟨p,hp,rfl⟩ t ht
    exact ((hgeometry p hp).2.2.2.1 t ht).2.1
  have hrows : ∀ q ∈ SV, ∀ t ∈ Icc q.1 (b q.2),
      ∀ W ∈ Icc (a t) q.2, (t,W) ∈ SV := by
    rintro q ⟨p,hp,rfl⟩ t ht W hW
    have hz := ((hgeometry p hp).2.2.2.1 t ht).2.2 W hW
    obtain ⟨z,hz,he⟩ := hz
    refine ⟨z,hpast p hp ?_,he⟩
    rw [regionIIUVRect_eq_sourceSet] at hz
    exact hz
  have hU := (contDiffOn_partialU (n := 1) hψ hQ).continuousOn.mono hSVQ
  have hV := (contDiffOn_partialV (n := 1) hψ hQ).continuousOn.mono hSVQ
  have hw (d : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d) SV :=
    Rii283.Bulk.power_fst_continuous hu d
  have hi : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) SV :=
    continuousOn_fst.abs.inv₀ (fun p hp => (abs_pos.mpr (hu p hp).ne).ne')
  have H1 := curvilinear_integrals_continuous ha hb horder hrow hrows (hV.pow 2)
  have H2 := curvilinear_integrals_continuous ha hb horder hrow hrows (hi.mul (hV.pow 2))
  have H3 := curvilinear_integrals_continuous ha hb horder hrow hrows ((hw (c ^ 2)).mul (hU.pow 2))
  have hmaps : MapsTo chart S SV := fun p hp => ⟨p,hp,rfl⟩
  obtain ⟨hG3,hG4⟩ := geometric_bootstrap_functionals_continuous hc0 hc1 hΛ hSol hSD hS
  intro i
  fin_cases i
  · exact ((hw _).mul (H1.1.add H2.2.2)).comp hchart.continuousOn hmaps
  · exact ((hw _).mul H3.2.1).comp hchart.continuousOn hmaps
  · exact hG3
  · exact hG4

end CriticalCollapse.NonColl
