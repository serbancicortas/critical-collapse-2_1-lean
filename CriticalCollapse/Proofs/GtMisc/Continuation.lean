module

public import Mathlib
public import CriticalCollapse.Proofs.Geom.FirstSingular
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Geom

/--: the set whose real supremum is the
continuation cutoff. This retains all real s≤u_p, including negative s. -/
def agreementCuts {E : Type*} (rIn : ℝ) (p : ℝ × ℝ)
    (f g : ℝ × ℝ → E) : Set ℝ :=
  {s | s ≤ p.1 ∧ ∀ q ∈ pastBox rIn p, q.1 ≤ s → f q = g q}

/--: the continuation supremum s*. -/
noncomputable def agreementSup {E : Type*} (rIn : ℝ) (p : ℝ × ℝ)
    (f g : ℝ × ℝ → E) : ℝ := sSup (agreementCuts rIn p f g)

/--: the three physical fields compared in
uniqueness, with the positive squared lapse as in the frozen model. -/
def fieldTuple (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r p,Ω2 p,φ p)

/-- Graph node GT-19#continuation-sup:
the past P(p) is compact, including the initial-cone and centre boundaries. -/
theorem gt19_isCompact_past (rIn : ℝ) (p : ℝ × ℝ) : IsCompact (pastBox rIn p) :=
  (isCompact_domainOfDependence rIn).of_isClosed_subset
    (isClosed_pastBoxSet rIn p) (fun _ h => h.1)

/-- Graph node GT-19#continuation-sup:
a development contains the whole past of each of its points. -/
theorem gt19_past_subset {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) : pastBox rIn p ⊆ D := by
  intro q hq
  exact hdev.2.2.2.1 p hp q hq.1 hq.2.1 hq.2.2

/-- Graph node GT-19#continuation-sup (GT-06 L.222–232): same data force equality of all three initial traces,
including the squared lapse, without an extra lapse-data assumption. -/
theorem gt19_cone_agreement {k₁ k₂ : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂) :
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (initialCone rIn) := by
  intro q hq
  have hq' : q = (0,q.2) := Prod.ext hq.1 rfl
  have ht : q.2 ∈ Icc 0 (2*rIn) := hq.2
  have hΩ₁ := Gt06b.gt06_coneOmegaFormula h₁ ht
  have hΩ₂ := Gt06b.gt06_coneOmegaFormula h₂ ht
  have hΩ : Ω₁ q = Ω₂ q := by rw [hq',hΩ₁,hΩ₂]
  have hd₁ := Gt06b.gt06_coneRadiusAndScalar h₁ hq
  have hd₂ := Gt06b.gt06_coneRadiusAndScalar h₂ hq
  exact Prod.ext (hd₁.1.trans hd₂.1.symm)
    (Prod.ext hΩ (hd₁.2.trans hd₂.2.symm))

/-- Graph node GT-19#continuation-sup:
agreement at u=0 supplies the nonempty cutoff set and 0≤s*≤u_p. -/
theorem gt19_sup_bounds {E : Type*} {rIn : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ domainOfDependence rIn) {f g : ℝ × ℝ → E}
    (hbase : ∀ q ∈ pastBox rIn p, q.1 = 0 → f q = g q) :
    (0 : ℝ) ∈ agreementCuts rIn p f g ∧
    0 ≤ agreementSup rIn p f g ∧ agreementSup rIn p f g ≤ p.1 := by
  have hzero : (0 : ℝ) ∈ agreementCuts rIn p f g := by
    refine ⟨hp.1,?_⟩
    intro q hq hq0
    exact hbase q hq (le_antisymm hq0 hq.1.1)
  have hb : BddAbove (agreementCuts rIn p f g) := ⟨p.1,fun _ hs => hs.1⟩
  exact ⟨hzero,le_csSup hb hzero,csSup_le ⟨0,hzero⟩ (fun _ hs => hs.1)⟩

/-- Graph node GT-19#continuation-sup:
every point strictly before the supremum belongs to an agreement prefix. -/
theorem gt19_agree_before_sup {E : Type*} {rIn : ℝ} {p q : ℝ × ℝ}
    {f g : ℝ × ℝ → E} (hne : (agreementCuts rIn p f g).Nonempty)
    (hq : q ∈ pastBox rIn p) (hu : q.1 < agreementSup rIn p f g) :
    f q = g q := by
  obtain ⟨s,hs,hqs⟩ := exists_lt_of_lt_csSup hne hu
  exact hs.2 q hq hqs.le

/-- Graph node GT-19#continuation-sup, the
closedness step: continuity on P(p) extends agreement to u=s*, using horizontal
segments in P(p), including when s*=0. No global regularity is required. -/
theorem gt19_agree_at_sup {E : Type*} [TopologicalSpace E] [T2Space E]
    {rIn : ℝ} {p : ℝ × ℝ} (hp : p ∈ domainOfDependence rIn)
    {f g : ℝ × ℝ → E} (hf : ContinuousOn f (pastBox rIn p))
    (hg : ContinuousOn g (pastBox rIn p))
    (hbase : ∀ q ∈ pastBox rIn p, q.1=0 → f q=g q) :
    agreementSup rIn p f g ∈ agreementCuts rIn p f g := by
  obtain ⟨hz,hlo,hhi⟩ := gt19_sup_bounds hp hbase
  refine ⟨hhi,?_⟩
  intro q hq hqu
  by_cases hq0 : q.1=0
  · exact hbase q hq hq0
  have hpos : 0 < q.1 := lt_of_le_of_ne hq.1.1 (Ne.symm hq0)
  by_cases hlt : q.1 < agreementSup rIn p f g
  · exact gt19_agree_before_sup ⟨0,hz⟩ hq hlt
  have heq : q.1=agreementSup rIn p f g := le_antisymm hqu (le_of_not_gt hlt)
  have hmaps : MapsTo (fun t : ℝ => (t,q.2)) (Icc 0 q.1) (pastBox rIn p) := by
    intro t ht
    exact ⟨⟨ht.1,ht.2.trans hq.1.2.1,hq.1.2.2⟩,ht.2.trans hq.2.1,hq.2.2⟩
  have hfc : ContinuousOn (fun t => f (t,q.2)) (Icc 0 q.1) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hgc : ContinuousOn (fun t => g (t,q.2)) (Icc 0 q.1) :=
    hg.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have he : EqOn (fun t => f (t,q.2)) (fun t => g (t,q.2)) (Ico 0 q.1) := by
    intro t ht
    exact gt19_agree_before_sup ⟨0,hz⟩ (hmaps ⟨ht.1,ht.2.le⟩) (by simpa [← heq] using ht.2)
  have hclosed := he.of_subset_closure hfc hgc Ico_subset_Icc_self
    (by rw [closure_Ico (ne_of_lt hpos)])
  exact hclosed ⟨hpos.le,le_rfl⟩

/-- Graph node GT-19#continuation-sup,
order-theoretic final step: if agreement can be extended past each closed
proper cutoff, the cutoff supremum is u_p and the fields agree on P(p).
The advancement premise is the still-required application of GT-18p and GT-17;
this is an intermediate lemma, not a proof of that application. -/
theorem gt19_sup_eq_of_advancement {E : Type*} [TopologicalSpace E] [T2Space E]
    {rIn : ℝ} {p : ℝ × ℝ} (hp : p ∈ domainOfDependence rIn)
    {f g : ℝ × ℝ → E} (hf : ContinuousOn f (pastBox rIn p))
    (hg : ContinuousOn g (pastBox rIn p))
    (hbase : ∀ q ∈ pastBox rIn p, q.1=0 → f q=g q)
    (hstep : ∀ s ∈ agreementCuts rIn p f g, 0 ≤ s → s < p.1 →
      ∃ t ∈ agreementCuts rIn p f g, s < t) :
    agreementSup rIn p f g=p.1 ∧ EqOn f g (pastBox rIn p) := by
  obtain ⟨hz,hlo,hhi⟩ := gt19_sup_bounds hp hbase
  have hmem := gt19_agree_at_sup hp hf hg hbase
  have hb : BddAbove (agreementCuts rIn p f g) := ⟨p.1,fun _ hs => hs.1⟩
  have heq : agreementSup rIn p f g=p.1 := by
    apply le_antisymm hhi
    by_contra h
    obtain ⟨t,ht,hst⟩ := hstep _ hmem hlo (lt_of_not_ge h)
    have htbound := le_csSup hb ht
    exact (not_lt_of_ge htbound) hst
  exact ⟨heq,fun q hq => hmem.2 q hq (by rw [heq]; exact hq.2.1)⟩

/-- Graph node GT-19#continuation-sup:
the actual fields of two developments of the same data agree on the closed
prefix through s*. Only the strict advancement argument remains. -/
theorem gt19_developments_agree_at_sup {k₁ k₂ : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂)
    {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂) :
    agreementSup rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) ∈
      agreementCuts rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) := by
  have hsub₁ := gt19_past_subset h₁ hp.1
  have hsub₂ := gt19_past_subset h₂ hp.2
  have hs₁ := h₁.2.2.2.2.2.1
  have hs₂ := h₂.2.2.2.2.2.1
  apply gt19_agree_at_sup (h₁.2.1 hp.1)
  · exact (hs₁.2.2.2.1.continuousOn.prodMk
      (hs₁.2.2.1.continuousOn.prodMk hs₁.2.2.2.2.1.continuousOn)).mono hsub₁
  · exact (hs₂.2.2.2.1.continuousOn.prodMk
      (hs₂.2.2.1.continuousOn.prodMk hs₂.2.2.2.2.1.continuousOn)).mono hsub₂
  · intro q hq hq0
    apply gt19_cone_agreement h₁ h₂
    exact ⟨hq0,by linarith [hq.1.1,hq.1.2.1],hq.1.2.2⟩

end CriticalCollapse.GtMisc
