module

public import CriticalCollapse.Proofs.Gt214.Overlap

@[expose] public section
namespace CriticalCollapse.Gt214
open Set Filter Topology LocRi191 CentreExt

/-- Graph node GT-23, Steps 3–4:
glue a positive-radius closed rectangle solution to the development and
apply maximality. The top edge is included when it is I_T, because the
union is open relative to the frozen domain of dependence. -/
theorem gt23_openRectangle_in_maximal {k : ℕ} {Λ rIn u₁ U v₁ V g : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < U) (hv : v₁ < V) (hg : 0 < g) (hsep : U < v₁)
    (hST : Icc u₁ U ×ˢ Icc v₁ V ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ V ⊆ D) (hB : Icc u₁ U ×ˢ {v₁} ⊆ D)
    (X : RectangleStep k Λ u₁ U v₁ V g Ω r φ) :
    ∀ p ∈ Icc u₁ U ×ˢ Icc v₁ V, u₁ < p.1 → p.1 < U → v₁ < p.2 →
      (p.2 < V ∨ V = 2*rIn) → p ∈ D := by
  classical
  let W := if V = 2*rIn then V+1 else V
  let OQ := Ioo u₁ U ×ˢ Ioo v₁ W
  let Q := OQ ∩ domainOfDependence rIn
  let S := Icc u₁ U ×ˢ Icc v₁ V
  let E := D ∪ Q
  let Ω' := fun p => if p ∈ D then Ω p else X.lapse p
  let r' := fun p => if p ∈ D then r p else X.radius p
  let φ' := fun p => if p ∈ D then φ p else X.scalar p
  have hQO : IsOpen OQ := isOpen_Ioo.prod isOpen_Ioo
  have hQS : Q ⊆ S := by
    intro p hp
    refine ⟨⟨hp.1.1.1.le,hp.1.1.2.le⟩,hp.1.2.1.le,?_⟩
    by_cases hV : V = 2*rIn
    · exact hp.2.2.2.trans_eq hV.symm
    · have hh := hp.1.2.2
      simpa only [W,ite_eq_right hV] using hh.le
  have hQoff : ∀ p ∈ Q, p ∉ centerLine := by
    intro p hp hc
    change p.1 = p.2 at hc
    have hs := hQS hp
    linarith [hs.1.2,hs.2.1]
  have hDE : D ⊆ E := fun _ hp => Or.inl hp
  have hET : E ⊆ domainOfDependence rIn := fun _ hp =>
    hp.elim (fun hpD => hmax.1.2.1 hpD) And.right
  have hov := gt23_positive_step_overlap hmax.1 hg hsep hST X
  have heD : EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
    exact ⟨fun p hp => by simp only [Ω',ite_eq_left hp],
      fun p hp => by simp only [r',ite_eq_left hp],
      fun p hp => by simp only [φ',ite_eq_left hp]⟩
  have heS : EqOn Ω' X.lapse S ∧ EqOn r' X.radius S ∧ EqOn φ' X.scalar S := by
    have hh : ∀ p ∈ S, Ω' p = X.lapse p ∧ r' p = X.radius p ∧ φ' p = X.scalar p := by
      intro p hp
      by_cases hpD : p ∈ D
      · exact ⟨(heD.1 hpD).trans (hov.1 ⟨hpD,hp⟩),
          (heD.2.1 hpD).trans (hov.2.1 ⟨hpD,hp⟩),
          (heD.2.2 hpD).trans (hov.2.2 ⟨hpD,hp⟩)⟩
      · simp only [Ω',r',φ',ite_eq_right hpD,and_self]
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  obtain ⟨O,hO,hDO⟩ := hmax.1.2.2.1
  have hEO : E = (O ∪ OQ) ∩ domainOfDependence rIn := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨Or.inl ((hDO ▸ hp).1),hmax.1.2.1 hp⟩
      · exact ⟨Or.inr hp.1,hp.2⟩
    · rintro ⟨hp,hpT⟩
      rcases hp with hp | hp
      · exact Or.inl (hDO ▸ ⟨hp,hpT⟩)
      · exact Or.inr ⟨hp,hpT⟩
  have hUE : UniqueDiffOn ℝ E := by
    rw [hEO,inter_comm]
    exact (uniqueDiffOn_centreTriangle (show 0 < 2*rIn by linarith [hmax.1.1])).inter
      (hO.union hQO)
  have hDgerm {p : ℝ × ℝ} (hp : p ∈ D) : D =ᶠ[𝓝 p] E := by
    apply CextO.set_germ_of_mem_nhdsWithin hDE
    apply mem_of_superset (inter_mem_nhdsWithin E (hO.mem_nhds (hDO ▸ hp).1))
    rintro q ⟨hqE,hqO⟩
    rw [hDO]
    exact ⟨hqO,hET hqE⟩
  have hSgerm {p : ℝ × ℝ} (hp : p ∈ Q) : S =ᶠ[𝓝 p] E := by
    filter_upwards [hQO.mem_nhds hp.1] with q hq
    apply propext
    constructor
    · intro hqS; exact Or.inr ⟨hq,hST hqS⟩
    · intro hqE; exact hQS ⟨hq,hET hqE⟩
  have hsol : IsDoubleNullSolution k Λ E Ω' r' φ' := by
    apply doubleNullSolution_of_local_models X.solution.1 hUE
    intro p hp
    rcases hp with hp | hp
    · exact ⟨D,Ω,r,φ,hp,hmax.1.2.2.2.2.2.1,hDgerm hp,heD⟩
    · exact ⟨S,X.lapse,X.radius,X.scalar,hQS hp,X.solution,hSgerm hp,heS⟩
  have hpast : ∀ p ∈ E, ∀ q ∈ domainOfDependence rIn,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ E := by
    intro p hp q hq hqu hqv
    rcases hp with hp | hp
    · exact Or.inl (hmax.1.2.2.2.1 p hp q hq hqu hqv)
    · by_cases huq : q.1 ≤ u₁
      · exact Or.inl (hmax.1.2.2.2.1 (u₁,V) (hL ⟨rfl,hv.le,le_rfl⟩) q hq huq
          (hqv.trans (hQS hp).2.2))
      by_cases hvq : q.2 ≤ v₁
      · exact Or.inl (hmax.1.2.2.2.1 (U,v₁) (hB ⟨⟨hu.le,le_rfl⟩,rfl⟩) q hq
          (hqu.trans (hQS hp).1.2) hvq)
      · exact Or.inr ⟨⟨⟨lt_of_not_ge huq,hqu.trans_lt hp.1.1.2⟩,
          lt_of_not_ge hvq,hqv.trans_lt hp.1.2.2⟩,hq⟩
  have hdev : IsDevelopment k Λ rIn φd E Ω' r' φ' := by
    refine ⟨hmax.1.1,hET,⟨O ∪ OQ,hO.union hQO,hEO⟩,hpast,
      fun p hp => hDE (hmax.1.2.2.2.2.1 hp),hsol,?_,?_,?_⟩
    · intro p hp
      rcases hp with hp | hp
      · rw [heD.2.1 hp]
        exact hmax.1.2.2.2.2.2.2.1 p hp
      · rw [heS.2.1 (hQS hp)]
        have hpos : 0 < X.radius p := lt_of_lt_of_le (by linarith : 0 < g/2)
          (X.radiusLower p (hQS hp))
        exact ⟨hpos.le,iff_of_false hpos.ne' (hQoff p hp)⟩
    · intro p hp hΓ
      have hpD : p ∈ D := hp.elim id (fun hpQ => (hQoff p hpQ hΓ).elim)
      have hrg : r =ᶠ[𝓝[D] p] r' :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (heD.2.1 hq).symm)
      rw [← CextO.hawkingMass_germ_eq (hDgerm hpD) (heD.1 hpD).symm hrg (heD.2.1 hpD).symm]
      exact hmax.1.2.2.2.2.2.2.2.1 p hpD hΓ
    · intro p hp
      have hpD := hmax.1.2.2.2.2.1 hp
      rw [heD.2.1 hpD,heD.2.2 hpD]
      exact hmax.1.2.2.2.2.2.2.2.2 p hp
  have hED : E = D := hmax.2 E Ω' r' φ' hdev hDE heD.1.symm heD.2.1.symm heD.2.2.symm
  intro p hp hpu hpU hpv hpV
  have hpW : p.2 < W := by
    by_cases hV : V = 2*rIn
    · dsimp [W]; rw [ite_eq_left hV]; linarith [hp.2.2]
    · dsimp [W]; rw [ite_eq_right hV]
      exact hpV.resolve_right hV
  have hpE : p ∈ E := Or.inr ⟨⟨⟨hpu,hpU⟩,hpv,hpW⟩,hST hp⟩
  rwa [hED] at hpE

end CriticalCollapse.Gt214
