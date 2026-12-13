module

public import CriticalCollapse.Proofs.GtMisc.Continuation
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Geom Goursat

/-- Graph node GT-19#continuation-sup:
on an off-centre compact rectangle inside two developments, GT-17 gives
agreement from equal edge values. Radius lower bounds and all regularity
premises of GT-17 are derived, not assumed. -/
theorem gt19_rectangle_agreement {k₁ k₂ : ℕ} {Λ rIn u₀ u₁ v₀ v₁ : ℝ}
    {φd : ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂)
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hoff : u₁ < v₀)
    (hsub : Icc u₀ u₁ ×ˢ Icc v₀ v₁ ⊆ D₁ ∩ D₂)
    (hL : ∀ v ∈ Icc v₀ v₁,
      fieldTuple Ω₁ r₁ φ₁ (u₀,v)=fieldTuple Ω₂ r₂ φ₂ (u₀,v))
    (hB : ∀ u ∈ Icc u₀ u₁,
      fieldTuple Ω₁ r₁ φ₁ (u,v₀)=fieldTuple Ω₂ r₂ φ₂ (u,v₀)) :
    EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQn : Q.Nonempty := ⟨(u₀,v₀),⟨le_rfl,hu.le⟩,le_rfl,hv.le⟩
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hp₁ : ∀ p ∈ Q, 0 < r₁ p := by
    intro p hp
    have hr := h₁.2.2.2.2.2.2.1 p (hsub hp).1
    apply lt_of_le_of_ne hr.1
    intro he
    have hc := hr.2.mp he.symm
    change p.1=p.2 at hc
    linarith [hp.1.2,hp.2.1]
  have hp₂ : ∀ p ∈ Q, 0 < r₂ p := by
    intro p hp
    have hr := h₂.2.2.2.2.2.2.1 p (hsub hp).2
    apply lt_of_le_of_ne hr.1
    intro he
    have hc := hr.2.mp he.symm
    change p.1=p.2 at hc
    linarith [hp.1.2,hp.2.1]
  have hs₁ := h₁.2.2.2.2.2.1
  have hs₂ := h₂.2.2.2.2.2.1
  obtain ⟨a,ha,hamin⟩ := hQc.exists_isMinOn hQn
    (hs₁.2.2.2.1.continuousOn.mono (fun _ hp => (hsub hp).1))
  obtain ⟨b,hb,hbmin⟩ := hQc.exists_isMinOn hQn
    (hs₂.2.2.2.1.continuousOn.mono (fun _ hp => (hsub hp).2))
  let r₀ := min (r₁ a) (r₂ b)
  have hr₀ : 0 < r₀ := lt_min (hp₁ a ha) (hp₂ b hb)
  have hrad₁ : ∀ p ∈ Q, r₀ ≤ r₁ p := fun p hp => (min_le_left _ _).trans (hamin hp)
  have hrad₂ : ∀ p ∈ Q, r₀ ≤ r₂ p := fun p hp => (min_le_right _ _).trans (hbmin hp)
  have hQu : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁=Q := by rw [uIcc_of_le hu.le,uIcc_of_le hv.le]
  have hW₁ := Model2.isC1WaveSolution_of_doubleNull_subset hr₀ hu.ne hv.ne hs₁
    (fun p hp => (hsub (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp)).1) (fun p hp => hrad₁ p (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp))
  have hW₂ := Model2.isC1WaveSolution_of_doubleNull_subset hr₀ hu.ne hv.ne hs₂
    (fun p hp => (hsub (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp)).2) (fun p hp => hrad₂ p (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp))
  have hlog {p : ℝ × ℝ} (he : fieldTuple Ω₁ r₁ φ₁ p=fieldTuple Ω₂ r₂ φ₂ p) :
      (r₁ p,Real.log (Ω₁ p),φ₁ p)=(r₂ p,Real.log (Ω₂ p),φ₂ p) := by
    have hr : r₁ p=r₂ p := congrArg (fun x : ℝ × ℝ × ℝ => x.1) he
    have hΩ : Ω₁ p=Ω₂ p := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) he
    have hφ : φ₁ p=φ₂ p := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) he
    exact Prod.ext hr (Prod.ext (congrArg Real.log hΩ) hφ)
  have huniq := gt17_uniqueness hr₀ hW₁ hW₂
    (fun p hp => hrad₁ p (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp)) (fun p hp => hrad₂ p (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp))
    (fun v hv' => hlog (hL v (by simpa only [uIcc_of_le hv.le] using hv')))
    (fun u hu' => hlog (hB u (by simpa only [uIcc_of_le hu.le] using hu')))
  intro p hp
  have he := huniq p (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hp)
  have hr := congrArg Prod.fst he
  have hω := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) he
  have hφ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) he
  have hΩ := Real.log_injOn_pos (hs₁.2.2.2.2.2.1 p (hsub hp).1)
    (hs₂.2.2.2.2.2.1 p (hsub hp).2) hω
  exact Prod.ext hr (Prod.ext hΩ hφ)

/-- Graph node GT-19#continuation-sup:
centre-triangle agreement extends a closed agreement prefix past s using the
landed GT-17 theorem. The sole additional input of this intermediate is the
centre-triangle conclusion; no strip estimate or strip uniqueness is assumed. -/
theorem gt19_advancement_of_centreAgreement {k₁ k₂ : ℕ} {Λ rIn s a : ℝ}
    {φd : ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDevelopment k₁ Λ rIn φd D₁ Ω₁ r₁ φ₁)
    (h₂ : IsDevelopment k₂ Λ rIn φd D₂ Ω₂ r₂ φ₂)
    {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂)
    (hs : s ∈ agreementCuts rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂))
    (hs0 : 0 ≤ s) (hsu : s < p.1) (ha : 0 < a)
    (hcentre : EqOn (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂)
      (pastBox rIn p ∩ CentreExt.centreTriangle s (s+a))) :
    ∃ t ∈ agreementCuts rIn p (fieldTuple Ω₁ r₁ φ₁) (fieldTuple Ω₂ r₂ φ₂), s < t := by
  let t := min p.1 (s+a/4)
  have hst : s < t := lt_min hsu (by linarith)
  have htu : t ≤ p.1 := min_le_left _ _
  have hta : t < s+a/2 := (min_le_right _ _).trans_lt (by linarith)
  have hdom := h₁.2.1 hp.1
  have hsubP : pastBox rIn p ⊆ D₁ ∩ D₂ :=
    fun q hq => ⟨gt19_past_subset h₁ hp.1 hq,gt19_past_subset h₂ hp.2 hq⟩
  refine ⟨t,⟨htu,?_⟩,hst⟩
  intro q hq hqt
  by_cases hqs : q.1 ≤ s
  · exact hs.2 q hq hqs
  have hsq : s ≤ q.1 := (lt_of_not_ge hqs).le
  by_cases hqv : q.2 ≤ s+a
  · exact hcentre ⟨hq,hsq,hq.1.2.1,hqv⟩
  have hvp : s+a/2 < p.2 := by linarith [hq.2.2]
  have hrectP : Icc s t ×ˢ Icc (s+a/2) p.2 ⊆ pastBox rIn p := by
    intro z hz
    exact ⟨⟨hs0.trans hz.1.1,by linarith [hz.1.2,hz.2.1],hz.2.2.trans hdom.2.2⟩,
      hz.1.2.trans htu,hz.2.2⟩
  have heq := gt19_rectangle_agreement h₁ h₂ hst hvp hta
    (fun z hz => hsubP (hrectP hz))
    (fun v hv => hs.2 (s,v) (hrectP ⟨⟨le_rfl,hst.le⟩,hv⟩) le_rfl)
    (fun u hu => hcentre ⟨hrectP ⟨hu,le_rfl,hvp.le⟩,
      hu.1,by linarith [hu.2],by linarith⟩)
  apply heq
  exact ⟨⟨hsq,hqt⟩,⟨by linarith,hq.2.2⟩⟩

end CriticalCollapse.GtMisc
