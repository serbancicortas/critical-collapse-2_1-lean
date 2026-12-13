module

public import CriticalCollapse.Proofs.Gcc258.BncLipschitz

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4

/-- Graph node BNC09-01S(b), RCB-4: every
short horizontal pair in the left strip belongs to one admissible triangle
of the uniform width. The triangle is placed explicitly at the upper edge
when the pair is too close to the final cone. -/
theorem bnc0901S_shortPairTriangle {lo hi δ ρ s t : ℝ}
    (hwidth : δ ≤ hi-lo) (hρ : 0 ≤ ρ) (hρδ : ρ ≤ δ/2)
    (hs : s ∈ Icc (lo+ρ) (hi-ρ)) (ht : t ∈ Icc (lo+ρ) (hi-ρ))
    (hstep : |t-s| ≤ δ-2*ρ) :
    ∃ a, lo ≤ a ∧ a+δ ≤ hi ∧ (ρ,s) ∈ deltaJ a δ ∧ (ρ,t) ∈ deltaJ a δ := by
  let a := min (min s t-ρ) (hi-δ)
  have hmin : max s t-min s t ≤ δ-2*ρ := by
    rcases le_total s t with h | h
    · simpa only [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)] using hstep
    · simpa only [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using hstep
  have ha : lo ≤ a := le_min (by
    have H := le_min hs.1 ht.1
    linarith) (by linarith)
  have hau : a+δ ≤ hi := by have H := min_le_right (min s t-ρ) (hi-δ); dsimp [a]; linarith
  have hal : a ≤ min s t-ρ := min_le_left _ _
  have hab : max s t+ρ-δ ≤ a := le_min (by linarith)
    (by have H := max_le hs.2 ht.2; linarith)
  refine ⟨a,ha,hau,⟨hρ,hρδ,?_,?_⟩,⟨hρ,hρδ,?_,?_⟩⟩
  · linarith [min_le_left s t]
  · linarith [le_max_left s t]
  · linarith [min_le_right s t]
  · linarith [le_max_right s t]

/-- Graph node BNC09-01S(b), RCB-4: a
uniform estimate on each admissible centre triangle chains to the entire
horizontal strip at every rho strictly below half the width. This helper
is stated for one scalar jet Z, so it applies to every jet in clause (b). -/
theorem bnc0901S_stripChaining {Z : ℝ × ℝ → ℝ} {lo hi δ K ρ : ℝ}
    (hwidth : δ ≤ hi-lo) (hρ : 0 ≤ ρ) (hρδ : ρ < δ/2)
    (hlocal : ∀ a, lo ≤ a → a+δ ≤ hi →
      ∀ s t : ℝ, (ρ,s) ∈ deltaJ a δ → (ρ,t) ∈ deltaJ a δ →
        |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s|) :
    ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
      |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s| := by
  apply bnc0901S_chaining (f := fun t => Z (ρ,t)) (h := δ-2*ρ) (by linarith)
  intro s hs t ht hst
  obtain ⟨a,ha,hb,hsa,hta⟩ := bnc0901S_shortPairTriangle hwidth hρ hρδ.le hs ht hst
  exact hlocal a ha hb s t hsa hta

/-- Graph node BNC09-01S(b), RCB-4 endpoint:
continuity in rho extends the chained estimate to rho=delta_L/2.
Only continuity on the closed left strip is used. -/
theorem bnc0901S_stripChaining_closed {Z : ℝ × ℝ → ℝ} {lo hi δ K : ℝ}
    (hδ : 0 < δ) (hwidth : δ ≤ hi-lo)
    (hZ : ContinuousOn Z {p | 0 ≤ p.1 ∧ p.1 ≤ δ/2 ∧ lo+p.1 ≤ p.2 ∧ p.2 ≤ hi-p.1})
    (hlocal : ∀ ρ ∈ Ico 0 (δ/2), ∀ a, lo ≤ a → a+δ ≤ hi →
      ∀ s t : ℝ, (ρ,s) ∈ deltaJ a δ → (ρ,t) ∈ deltaJ a δ →
        |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s|) :
    ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
      |Z (ρ,t)-Z (ρ,s)| ≤ K*|t-s| := by
  intro ρ hρ s hs t ht
  rcases lt_or_eq_of_le hρ.2 with hr | hr
  · exact bnc0901S_stripChaining hwidth hρ.1 hr (hlocal ρ ⟨hρ.1,hr⟩) s hs t ht
  subst ρ
  have hhalf : 0 < δ/2 := by linarith
  have hmem : δ/2 ∈ closure (Ico 0 (δ/2)) := by
    rw [closure_Ico hhalf.ne]
    exact ⟨hhalf.le,le_rfl⟩
  have hmaps (x : ℝ) (hx : x ∈ Icc (lo+δ/2) (hi-δ/2)) :
      MapsTo (fun r : ℝ => (r,x)) (Icc 0 (δ/2))
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ δ/2 ∧ lo+p.1 ≤ p.2 ∧ p.2 ≤ hi-p.1} := by
    intro r hr
    exact ⟨hr.1,hr.2,by dsimp only; linarith [hx.1,hr.2],by dsimp only; linarith [hx.2,hr.2]⟩
  have hc (x : ℝ) (hx : x ∈ Icc (lo+δ/2) (hi-δ/2)) :
      ContinuousOn (fun r : ℝ => Z (r,x)) (Icc 0 (δ/2)) :=
    hZ.comp (continuous_id.prodMk continuous_const).continuousOn (hmaps x hx)
  have hcont := ((hc t ht).sub (hc s hs)).abs
  apply ContinuousWithinAt.closure_le hmem
    ((hcont (δ/2) ⟨hhalf.le,le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const
  intro r hr
  apply bnc0901S_stripChaining hwidth hr.1 hr.2 (hlocal r hr)
  · exact ⟨by linarith [hs.1,hr.2],by linarith [hs.2,hr.2]⟩
  · exact ⟨by linarith [ht.1,hr.2],by linarith [ht.2,hr.2]⟩

end CriticalCollapse.Gcc258
