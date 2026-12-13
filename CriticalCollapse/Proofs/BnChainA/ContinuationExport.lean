module

public import CriticalCollapse.Proofs.BnChainA.ContinuationPositive

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom LocRi191 Gcc258

/-- Graph node BND-O1, regular-centre clause: on the retained polygon, the normalized
outgoing radius derivative and zero diagonal trace imply the incoming
normalization and zero physical Hawking mass, including the two vertices. -/
theorem bndO1_centre_mass {Λ u₁ uS X₂ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₁ < uS) (hX : uS ≤ X₂)
    (hs : IsDoubleNullSolution 3 Λ (kM u₁ uS X₂) Ω r φ)
    (hc : ∀ p ∈ kM u₁ uS X₂ ∩ centerLine,
      r p = 0 ∧ partialV (kM u₁ uS X₂) r p = 1/2 ∧ Ω p = 1) :
    ∀ p ∈ kM u₁ uS X₂ ∩ centerLine,
      partialU (kM u₁ uS X₂) r p = -1/2 ∧
      hawkingMass Λ (kM u₁ uS X₂) Ω r p = 0 := by
  let K := kM u₁ uS X₂
  intro p hp
  have he : p.1 = p.2 := hp.2
  rcases p with ⟨t,v⟩
  dsimp at he
  subst v
  have htrace : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ K} t := by
    have hh : {s : ℝ | (s,s) ∈ K} = Icc u₁ uS := by
      ext s
      simp only [K,kM,mem_ofPred_eq,mem_Icc]
      constructor
      · intro h
        exact ⟨h.1,h.2.1⟩
      · intro h
        exact ⟨h.1,h.2,le_rfl,h.2.trans hX⟩
    rw [hh]
    exact uniqueDiffOn_Icc hu t ⟨hp.1.1,hp.1.2.1⟩
  have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hs.2.2.2.1.differentiableOn (by norm_num) _ hp.1)
    (fun s hs => (hc (s,s) ⟨hs,rfl⟩).1) htrace (hs.2.1 _ hp.1) hp.1
  have hh := hc (t,t) hp
  have hU : partialU (kM u₁ uS X₂) r (t,t) = -1/2 := by linarith [hh.2.1]
  refine ⟨hU,?_⟩
  simp only [hawkingMass,hh.1,hh.2.1,hh.2.2,hU]
  ring

/-- Graph node BND-O1, complete fixed-epsilon continuation implication
. For the
source mixed data and the same maximal backward development, both clauses
of BNASM-B2 imply the entire polygon is filled by one classical solution.
The data, regular centre including zero mass, and fixed-epsilon positivity
are retained directly. This implication still requires instantiation of
the source mixed data and of the regional predecessor on the actual family. -/
theorem bndO1_polygon_of_inputs {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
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
    d.domain = kM u₁ uS X₂ ∧
    IsDoubleNullSolution 3 Λ (kM u₁ uS X₂) d.lapse d.radius d.scalar ∧
    (EqOn d.lapse (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1) (dataM u₁ uS X₂) ∧
      EqOn d.radius (fun p => (mixedDatum uS a₀ XL p).1) (dataM u₁ uS X₂) ∧
      EqOn d.scalar (fun p => (mixedDatum uS a₀ XL p).2.2) (dataM u₁ uS X₂)) ∧
    (∀ p ∈ kM u₁ uS X₂ ∩ centerLine,
      d.radius p = 0 ∧ d.lapse p = 1 ∧
      partialV (kM u₁ uS X₂) d.radius p = 1/2 ∧
      hawkingMass Λ (kM u₁ uS X₂) d.lapse d.radius p = 0 ∧ d.scalar p = a₀ p.1) ∧
    (∀ p ∈ kM u₁ uS X₂, p ∉ centerLine → 0 < d.radius p) ∧
    (∃ c₀ > 0, ∀ p ∈ kM u₁ uS X₂,
      c₀ ≤ partialV (kM u₁ uS X₂) d.radius p ∧ c₀*(p.2-p.1) ≤ d.radius p) ∧
    (∃ M : ℝ, ∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M) := by
  obtain ⟨aN,haN,haNη,hCont⟩ := bndO1_fixed_epsilon_of_inputs hΛ hdata hcone d hmax
  refine ⟨aN,haN,haNη,?_⟩
  intro P₄ hBnasmB2
  obtain ⟨he,hs,hd,hpos,hc,hbound,hP₄⟩ := hCont P₄ hBnasmB2
  have hm := bndO1_centre_mass hdata.u_lt
    (show uS ≤ X₂ by linarith [hdata.eta_pos,hdata.eta_right]) hs
    (fun p hp => ⟨(hc p hp).1,(hc p hp).2.1,(hc p hp).2.2.1⟩)
  refine ⟨he,hs,hd,?_,hpos,hbound,hP₄⟩
  intro p hp
  exact ⟨(hc p hp).1,(hc p hp).2.2.1,(hc p hp).2.1,(hm p hp).2,(hc p hp).2.2.2⟩

end CriticalCollapse.BnChainA
