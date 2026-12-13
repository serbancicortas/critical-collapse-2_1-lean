module

public import CriticalCollapse.Proofs.BnChainA.Continuation
public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity
public import CriticalCollapse.Proofs.CentreGauge2.Centre

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom LocRi191 Gcc258

/-- Graph node BND-O1, discharge of B1-M: a positive outgoing datum supplies a fixed-epsilon positive
minimum. BND-POS then supplies the derivative and radius lower bounds
on the same maximal development, before any continuation is applied. -/
theorem bndO1_radius_bounds_from_data {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData 3 Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (hcone : ∀ t ∈ Icc uS X₂,
      0 < derivWithin (fun s => (XL s).1) (Icc uS X₂) t)
    (d : BackwardDevelopment 3 Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2)) :
    ∃ c₀ > 0, ∀ p ∈ d.domain,
      c₀ ≤ partialV d.domain d.radius p ∧ c₀*(p.2-p.1) ≤ d.radius p := by
  have hX : uS < X₂ := by linarith [hdata.eta_right,hdata.eta_pos]
  have hc : ContinuousOn (derivWithin (fun s => (XL s).1) (Icc uS X₂)) (Icc uS X₂) :=
    (hdata.cone_radius_regular.derivWithin (uniqueDiffOn_Icc hX)
      (m := 0) (by norm_num)).continuousOn
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc uS X₂).Nonempty from ⟨uS,le_rfl,hX.le⟩) hc
  let c₁ := derivWithin (fun s => (XL s).1) (Icc uS X₂) t
  have hc₁ : 0 < c₁ := hcone t ht
  let e : BackwardDevelopment 3 Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      (kM u₁ uS X₂ ∩ centerLine) a₀
      (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1)
      (fun p => (mixedDatum uS a₀ XL p).2.2) :=
    { d with
      positive := fun p hp hn => d.positive p hp (fun hg => hn ⟨d.sub hp,hg⟩)
      centre := fun p hp => d.centre p ⟨hp.1,hp.2.2⟩ }
  have hbound := Ri211.bndPos hΛ hX hc₁ e (fun s hs => by
    have he : (fun v => (mixedDatum uS a₀ XL (uS,v)).1) = fun v => (XL v).1 := by
      funext v
      simp [mixedDatum]
    rw [he]
    exact hm hs)
  exact ⟨min (1/2) c₁,lt_min (by norm_num) hc₁,hbound⟩

/-- Graph node BND-O1, fixed-epsilon assembly: the full BNASM-B2 conclusion retains the supplementary
natural-width P4 row. Positive outgoing data discharge B1-M internally;
GT-CONT-M gives one classical solution on the whole polygon, with its
actual data, normalized centre, positive outgoing derivative and radius.
The MixedData input is the source DM datum including its corner solution. -/
theorem bndO1_fixed_epsilon_of_inputs {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData 3 Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (hcone : ∀ t ∈ Icc uS X₂,
      0 < derivWithin (fun s => (XL s).1) (Icc uS X₂) t)
    (d : BackwardDevelopment 3 Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) :
    ∃ aN > 0, aN ≤ η ∧ ∀ (P₄ : Set (ℝ × ℝ)),
    (∃ M : ℝ,
      (∀ p ∈ d.domain \ mixedCollar u₁ uS X₂
        (mixedCentreWidth Λ u₁ uS η a₀ / 4) (aN / 2), d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M)) →
    d.domain=kM u₁ uS X₂ ∧
    IsDoubleNullSolution 3 Λ (kM u₁ uS X₂) d.lapse d.radius d.scalar ∧
    (EqOn d.lapse (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1) (dataM u₁ uS X₂) ∧
      EqOn d.radius (fun p => (mixedDatum uS a₀ XL p).1) (dataM u₁ uS X₂) ∧
      EqOn d.scalar (fun p => (mixedDatum uS a₀ XL p).2.2) (dataM u₁ uS X₂)) ∧
    (∀ p ∈ kM u₁ uS X₂, p ∉ centerLine → 0 < d.radius p) ∧
    (∀ p ∈ kM u₁ uS X₂ ∩ centerLine, d.radius p=0 ∧
      partialV (kM u₁ uS X₂) d.radius p=1/2 ∧ d.lapse p=1 ∧ d.scalar p=a₀ p.1) ∧
    (∃ c₀ > 0, ∀ p ∈ kM u₁ uS X₂,
      c₀ ≤ partialV (kM u₁ uS X₂) d.radius p ∧ c₀*(p.2-p.1) ≤ d.radius p) ∧
    (∃ M : ℝ, ∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M) := by
  obtain ⟨c₀,hc₀,hbound⟩ := bndO1_radius_bounds_from_data hΛ hdata hcone d
  obtain ⟨aN,haN,haNη,hCont⟩ := bndO1_continuation_of_bounds hΛ hdata d hmax
  refine ⟨aN,haN,haNη,?_⟩
  intro P₄ hBnasmB2
  obtain ⟨M,hM,hP₄⟩ := hBnasmB2
  obtain ⟨he,hs,hd,hpos,hcentre⟩ := hCont c₀ M hc₀
    (fun p hp => ⟨(hbound p hp.1).2,hM p hp⟩)
  refine ⟨he,hs,hd,hpos,hcentre,?_,M,hP₄⟩
  refine ⟨c₀,hc₀,?_⟩
  simpa only [he] using hbound

end CriticalCollapse.BnChainA
