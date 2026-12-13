module

public import CriticalCollapse.Proofs.RiEps.LapseCentreJets
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §§3.5, 4.3): the
entire closed centre segment has unique one-sided diagonal derivatives
on a nondegenerate graph strip, including both corner endpoints. -/
theorem graphStrip_diagonal_uniqueDiff
    {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hwidth : ∀ s ∈ Icc a b, s ≤ h s) :
    ∀ t, (t,t) ∈ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1} →
      UniqueDiffWithinAt ℝ
        {s : ℝ | (s,s) ∈ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1}} t := by
  intro t ht
  apply (uniqueDiffOn_Icc hab t ⟨ht.1,ht.2.1⟩).mono
  intro s hs
  exact ⟨hs.1,hs.2,le_rfl,hwidth s hs⟩

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §§3.5, 4.3): the
actual epsilon domain has unique diagonal derivatives at every centre
point under the same uniform order threshold already proved for the
Bondi chart. No centre geometry premise is added to this export. -/
theorem epsilonRegion_uniform_centreGeometry {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (Elem.eps1 uIn)),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
      (D ⊆ closure (interior D)) ∧
      ∀ t, (t,t) ∈ D → UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t := by
  obtain ⟨U,hU,H⟩ := epsilonRegion_uniform_order hn hLambda
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn eps heps D
  obtain ⟨hu,hwidth,hclosure⟩ := H c hc uIn huIn eps heps
  exact ⟨hclosure,graphStrip_diagonal_uniqueDiff hu (fun s hs => (hwidth s hs).le)⟩

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.2, Lemma J(a)): frozen
centre data and the radius equation force the second-u radius jet to
vanish. Diagonal trace differentiation is performed within the original
domain, including one-sided endpoints. -/
theorem radius_secondU_centre
    {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi : ℝ × ℝ → ℝ}
    {phiG : ℝ → ℝ} (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hd : HasCenterData D phiG O r phi)
    (hdiag : ∀ t, (t,t) ∈ D → UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hclosure : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    partialU D (partialU D r) (t,t) = 0 := by
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hru (s : ℝ) (hsp : (s,s) ∈ D) : partialU D r (s,s) = -(1/2:ℝ) := by
    have hz (w : ℝ) (hw : (w,w) ∈ D) : r (w,w) = 0 :=
      (hd.1 (w,w) hw).2.mpr rfl
    have H := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (hr.differentiableOn (by norm_num) _ hsp) hz (hdiag s hsp) (hs.2.1 _ hsp) hsp
    linarith only [H,(hd.2 (s,s) hsp rfl).1]
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (differentiableWithinAt_partialU hr hs.2.1 hp) hru (hdiag t hp) (hs.2.1 _ hp) hp
  have hc := partialU_partialV_comm hr hs.2.1 hp (hclosure hp)
  have hw := (hs.2.2.2.2.2.2 (t,t) hp).2.1
  have hz : r (t,t) = 0 := (hd.1 (t,t) hp).2.mpr rfl
  rw [hz,mul_zero] at hw
  linarith only [htan,hc,hw]

end CriticalCollapse.RiEps
