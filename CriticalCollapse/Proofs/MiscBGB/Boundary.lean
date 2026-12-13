module

public import CriticalCollapse.Model.DomainOfDependence
public import CriticalCollapse.Model.SingularBoundary
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set

/--: closure of the triangle truncated before its
positive centre parameter. -/
theorem truncatedTriangle_closure {R s : ℝ} (hs : 0 < s) :
    closure (domainOfDependence R ∩ {p : ℝ × ℝ | p.1 < s}) =
      domainOfDependence R ∩ {p : ℝ × ℝ | p.1 ≤ s} := by
  have hclosed : IsClosed (domainOfDependence R ∩ {p : ℝ × ℝ | p.1 ≤ s}) := by
    have h0 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have huv : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
    have hR : IsClosed {p : ℝ × ℝ | p.2 ≤ 2 * R} := isClosed_le continuous_snd continuous_const
    have hcut : IsClosed {p : ℝ × ℝ | p.1 ≤ s} := isClosed_le continuous_fst continuous_const
    exact (h0.inter (huv.inter hR)).inter hcut
  apply subset_antisymm
  · apply closure_minimal _ hclosed
    intro p hp
    exact ⟨hp.1, (show p.1 < s from hp.2).le⟩
  · rintro p ⟨hp, hps⟩
    change p.1 ≤ s at hps
    change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * R at hp
    rcases lt_or_eq_of_le hps with hlt | heq
    · exact subset_closure ⟨hp, hlt⟩
    · let f : ℝ → ℝ × ℝ := fun t => (t * s, p.2)
      have hf : Continuous f := (continuous_id.mul continuous_const).prodMk continuous_const
      have ht : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
        rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨by norm_num, le_rfl⟩
      have hm := mem_closure_image hf.continuousAt ht
      have him : f '' Ico (0 : ℝ) 1 ⊆
          domainOfDependence R ∩ {p : ℝ × ℝ | p.1 < s} := by
        rintro _ ⟨t, ht, rfl⟩
        have hts : t * s < s := by nlinarith [ht.2]
        exact ⟨⟨mul_nonneg ht.1 hs.le, by dsimp [f]; linarith [hp.2.1], hp.2.2⟩, hts⟩
      have hm' := closure_mono him hm
      dsimp only [f] at hm'
      rw [one_mul] at hm'
      have hpEq : p = (s, p.2) := Prod.ext heq rfl
      exact hpEq.symm ▸ hm'

/--: closure of the half-open centre segment. -/
theorem truncatedTriangle_center_closure {R s : ℝ} (hs : 0 < s) (hsR : s < 2 * R) :
    closure ((domainOfDependence R ∩ {p : ℝ × ℝ | p.1 < s}) ∩ centerLine) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ s ∧ p.1 = p.2} := by
  have hclosed : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ s ∧ p.1 = p.2} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_eq continuous_fst continuous_snd))
  apply subset_antisymm
  · apply closure_minimal _ hclosed
    rintro p ⟨⟨hp, hps⟩, he⟩
    exact ⟨hp.1, hps.le, he⟩
  · rintro p ⟨hp0, hps, he⟩
    rcases lt_or_eq_of_le hps with hlt | heq
    · exact subset_closure ⟨⟨⟨hp0, he.le, by linarith⟩, hlt⟩, he⟩
    · let f : ℝ → ℝ × ℝ := fun t => (t, t)
      have hf : Continuous f := continuous_id.prodMk continuous_id
      have ht : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico hs.ne]
        exact ⟨hs.le, le_rfl⟩
      have him : f '' Ico 0 s ⊆
          ((domainOfDependence R ∩ {p : ℝ × ℝ | p.1 < s}) ∩ centerLine) := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨⟨⟨ht.1, le_rfl, ht.2.le.trans hsR.le⟩, ht.2⟩, rfl⟩
      have hm := closure_mono him (mem_closure_image hf.continuousAt ht)
      have hp : p = (s, s) := Prod.ext heq (he.symm.trans heq)
      simpa only [f, hp] using hm

/-- Graph node SW2-BDRY: all seven boundary
clauses for every `0 < s < 2 R`, stated using the sealed predicates.
The triangle and the cutoff are the source hypotheses, so no gauge
construction or solution premise is needed for this point-set statement. -/
theorem sw2Bdry {R s : ℝ} (hs : 0 < s) (hsR : s < 2 * R) :
    let T := domainOfDependence R
    let D := T ∩ {p : ℝ × ℝ | p.1 < s}
    closure D = T ∩ {p : ℝ × ℝ | p.1 ≤ s} ∧
    closure D \ D = {s} ×ˢ Icc s (2 * R) ∧
    centerEndpoint D = {(s, s)} ∧
    centralSingularBoundary D = {s} ×ˢ Ioc s (2 * R) ∧
    singularBoundary R D = ∅ ∧
    D ≠ T ∧
    D ∩ (T ∩ {p : ℝ × ℝ | p.2 = 2 * R}) = Ico 0 s ×ˢ {2 * R} := by
  let T := domainOfDependence R
  let D := T ∩ {p : ℝ × ℝ | p.1 < s}
  have hcl : closure D = T ∩ {p : ℝ × ℝ | p.1 ≤ s} := truncatedTriangle_closure hs
  have hdiff : closure D \ D = {s} ×ˢ Icc s (2 * R) := by
    rw [hcl]
    ext p
    simp only [D, T, domainOfDependence, mem_sdiff, mem_inter_iff, mem_ofPred_eq,
      mem_prod, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp0, hpv, hpR⟩, hps⟩, hn⟩
      have : p.1 = s := by by_contra h; exact hn ⟨⟨hp0, hpv, hpR⟩, lt_of_le_of_ne hps h⟩
      exact ⟨this, by linarith, hpR⟩
    · rintro ⟨he, hlow, hhi⟩
      exact ⟨⟨⟨by linarith, by linarith, hhi⟩, he.le⟩, by rintro ⟨_, hh⟩; linarith⟩
  have hcen : centerEndpoint D = {(s, s)} := by
    unfold centerEndpoint
    rw [truncatedTriangle_center_closure hs hsR]
    ext p
    simp only [mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hp0, hps, he⟩, hn⟩
      have hpeq : p.1 = s := by
        by_contra h
        have hlt := lt_of_le_of_ne hps h
        exact hn ⟨⟨⟨hp0, he.le, by linarith⟩, hlt⟩, he⟩
      exact Prod.ext hpeq (he.symm.trans hpeq)
    · rintro rfl
      exact ⟨⟨hs.le, le_rfl, rfl⟩, by rintro ⟨⟨_, hh⟩, _⟩; exact lt_irrefl s hh⟩
  have hcentral : centralSingularBoundary D = {s} ×ˢ Ioc s (2 * R) := by
    unfold centralSingularBoundary
    rw [hcen, hcl]
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff, exists_eq_left,
      mem_prod, mem_Ioc, T, domainOfDependence]
    constructor
    · rintro ⟨⟨⟨_, _, hpR⟩, _⟩, he, hlt⟩
      exact ⟨he, hlt, hpR⟩
    · rintro ⟨he, hlt, hpR⟩
      exact ⟨⟨⟨by linarith, by linarith, hpR⟩, he.le⟩, he, hlt⟩
  refine ⟨hcl, hdiff, hcen, hcentral, ?_, ?_, ?_⟩
  · unfold singularBoundary
    rw [hdiff, hcen, hcentral]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨⟨he, hlo, hhi⟩, hn, hnc, _⟩ := hp
    rcases eq_or_lt_of_le hlo with heq | hlt
    · exact hn (Prod.ext he heq.symm)
    · exact hnc ⟨he, hlt, hhi⟩
  · intro he
    change D = T at he
    have hp : (s, s) ∈ T := ⟨hs.le, le_rfl, hsR.le⟩
    have hD : (s, s) ∈ D := by rw [he]; exact hp
    exact lt_irrefl s hD.2
  · ext p
    simp only [D, T, domainOfDependence, mem_inter_iff, mem_ofPred_eq,
      mem_prod, mem_Ico, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h0, _, _⟩, hlt⟩, _, he⟩
      exact ⟨⟨h0, hlt⟩, he⟩
    · rintro ⟨⟨h0, hlt⟩, he⟩
      exact ⟨⟨⟨h0, by linarith, he.le⟩, hlt⟩, ⟨h0, by linarith, he.le⟩, he⟩

end CriticalCollapse.MiscBGB
