module

public import CriticalCollapse.Proofs.GtMisc.ContinuationRectangle
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.GtMisc.LocalCentre

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Geom Gt18p

/-- Graph node GT-19#continuation-sup:
closed-prefix agreement for actual developments gives agreement on a positive
triangle based at (s,s), by translating and applying the proved GT-18p result. -/
theorem gt19_developments_centreAgreement {k₁ k₂ : ℕ} {Λ rIn s : ℝ}
    {φd : ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂)
    {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂)
    (hs : s ∈ agreementCuts rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂))
    (hs0 : 0 ≤ s) (hsu : s < p.1) :
    ∃ a > 0, EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂)
      (pastBox rIn p ∩ CentreExt.centreTriangle s (s+a)) := by
  let d := p.1-s
  have hd : 0 < d := sub_pos.mpr hsu
  have hdom := h₁.2.1 hp.1
  have htriP : CentreExt.centreTriangle s (s+d) ⊆ pastBox rIn p := by
    intro q hq
    have hqd : q.2 ≤ p.1 := by dsimp [d] at hq; linarith [hq.2.2]
    exact ⟨⟨hs0.trans hq.1,hq.2.1,hqd.trans (hdom.2.1.trans hdom.2.2)⟩,
      hq.2.1.trans hqd,hqd.trans hdom.2.1⟩
  have htri₁ : CentreExt.centreTriangle s (s+d) ⊆ D₁ := fun _ hq =>
    gt19_past_subset h₁ hp.1 (htriP hq)
  have htri₂ : CentreExt.centreTriangle s (s+d) ⊆ D₂ := fun _ hq =>
    gt19_past_subset h₂ hp.2 (htriP hq)
  obtain ⟨hsol₁,hRC₁⟩ := gt19_regularCentre_restrict h₁ hd htri₁
  obtain ⟨hsol₂,hRC₂⟩ := gt19_regularCentre_restrict h₂ hd htri₂
  have hshift₁ := gt19_solution_shift hsol₁
  have hshift₂ := gt19_solution_shift hsol₂
  have hRCshift₁ := gt19_regularCentre_shift hd hsol₁ hRC₁
  have hRCshift₂ := gt19_regularCentre_shift hd hsol₂ hRC₂
  have hmap : MapsTo (shiftPoint s) (CentreExt.centreTriangle 0 d)
      (CentreExt.centreTriangle s (s+d)) := by
    intro q hq
    rw [← gt19_shift_triangle s d]
    exact mem_image_of_mem _ hq
  have hrad₁ : ∀ q ∈ CentreExt.centreTriangle 0 d, q.1 < q.2 → 0 < r₁ (shiftPoint s q) := by
    intro q hq hlt
    have hr := h₁.2.2.2.2.2.2.1 _ (htri₁ (hmap hq))
    apply lt_of_le_of_ne hr.1
    intro he
    have hc := hr.2.mp he.symm
    change s+q.1=s+q.2 at hc
    linarith
  have hrad₂ : ∀ q ∈ CentreExt.centreTriangle 0 d, q.1 < q.2 → 0 < r₂ (shiftPoint s q) := by
    intro q hq hlt
    have hr := h₂.2.2.2.2.2.2.1 _ (htri₂ (hmap hq))
    apply lt_of_le_of_ne hr.1
    intro he
    have hc := hr.2.mp he.symm
    change s+q.1=s+q.2 at hc
    linarith
  have hcone : ∀ t ∈ Icc 0 d,
      fieldTuple Ω₁ r₁ φ₁ (shiftPoint s (0,t))=fieldTuple Ω₂ r₂ φ₂ (shiftPoint s (0,t)) := by
    intro t ht
    exact hs.2 _ (htriP (hmap ⟨le_rfl,ht.1,ht.2⟩)) (by simp [shiftPoint])
  have H : CentreComparison Λ d (fun q => Ω₁ (shiftPoint s q)) (fun q => Ω₂ (shiftPoint s q))
      (fun q => r₁ (shiftPoint s q)) (fun q => r₂ (shiftPoint s q))
      (fun q => φ₁ (shiftPoint s q)) (fun q => φ₂ (shiftPoint s q)) :=
    ⟨hshift₁,hshift₂,hRCshift₁,hRCshift₂,hrad₁,hrad₂,
      fun t ht => congrArg (fun x : ℝ × ℝ × ℝ => x.1) (hcone t ht),
      fun t ht => congrArg (fun x : ℝ × ℝ × ℝ => Real.log x.2.1) (hcone t ht),
      fun t ht => congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hcone t ht)⟩
  obtain ⟨a,ha,had,hr,hΩ,hφ⟩ := gt19_centre_localUniqueness hd H
  refine ⟨a,ha,?_⟩
  intro q hq
  have hq' : (q.1-s,q.2-s) ∈ CentreExt.centreTriangle 0 a :=
    ⟨by linarith [hq.2.1],by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
  have heq : shiftPoint s (q.1-s,q.2-s)=q := Prod.ext (by dsimp [shiftPoint]; ring) (by dsimp [shiftPoint]; ring)
  have heR := hr hq'
  have heΩ := hΩ hq'
  have heφ := hφ hq'
  dsimp only at heR heΩ heφ
  rw [heq] at heR heΩ heφ
  exact Prod.ext heR (Prod.ext heΩ heφ)

/-- Graph node GT-19#continuation-sup:
for any two developments of the same data and p in their intersection, the
continuation supremum equals u_p and all three fields agree on P(p).
Every local centre and rectangle uniqueness input is discharged by landed
GT-18p, GT-17 and GT-06, with frozen within-domain derivatives throughout. -/
theorem gt19_continuationSup {k₁ k₂ : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D₁ D₂ : Set (ℝ × ℝ)} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂)
    {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂) :
    agreementSup rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂)=p.1 ∧
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (pastBox rIn p) := by
  have hs₁ := h₁.2.2.2.2.2.1
  have hs₂ := h₂.2.2.2.2.2.1
  have hsub₁ := gt19_past_subset h₁ hp.1
  have hsub₂ := gt19_past_subset h₂ hp.2
  apply gt19_sup_eq_of_advancement (h₁.2.1 hp.1)
  · exact (hs₁.2.2.2.1.continuousOn.prodMk
      (hs₁.2.2.1.continuousOn.prodMk hs₁.2.2.2.2.1.continuousOn)).mono hsub₁
  · exact (hs₂.2.2.2.1.continuousOn.prodMk
      (hs₂.2.2.1.continuousOn.prodMk hs₂.2.2.2.2.1.continuousOn)).mono hsub₂
  · intro q hq hq0
    exact gt19_cone_agreement h₁ h₂ ⟨hq0,by linarith [hq.1.1,hq.1.2.1],hq.1.2.2⟩
  · intro s hs hs0 hsu
    obtain ⟨a,ha,hcentre⟩ := gt19_developments_centreAgreement h₁ h₂ hp hs hs0 hsu
    exact gt19_advancement_of_centreAgreement h₁ h₂ hp hs hs0 hsu ha hcentre

end CriticalCollapse.GtMisc
