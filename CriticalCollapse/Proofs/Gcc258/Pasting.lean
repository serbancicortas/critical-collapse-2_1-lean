module

public import CriticalCollapse.Proofs.LocRi191.Gluing
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Filter Topology LocRi191

/-- Graph node GT-CONT-C, assembly: compatible
closed classical solution pieces whose relative interiors cover E glue to
one classical solution on E. This is the local pasting step, with all
within-domain derivatives retained. -/
theorem gtContC_paste {ι : Type*} {k : ℕ} {Λ : ℝ} {E : Set (ℝ × ℝ)}
    (hk : 2 ≤ k) (hE : UniqueDiffOn ℝ E)
    (S : ι → Set (ℝ × ℝ)) (Ω r φ : ι → ℝ × ℝ → ℝ)
    (hs : ∀ i, IsDoubleNullSolution k Λ (S i) (Ω i) (r i) (φ i))
    (hcov : ∀ p ∈ E, ∃ i, p ∈ S i ∧ S i ∈ 𝓝[E] p)
    (hag : ∀ i j, EqOn (Ω i) (Ω j) (S i ∩ S j) ∧
      EqOn (r i) (r j) (S i ∩ S j) ∧ EqOn (φ i) (φ j) (S i ∩ S j)) :
    ∃ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ E Ω₀ r₀ φ₀ ∧
      (∀ i, EqOn Ω₀ (Ω i) (E ∩ S i) ∧ EqOn r₀ (r i) (E ∩ S i) ∧
        EqOn φ₀ (φ i) (E ∩ S i)) ∧
      (∀ i p, p ∈ E ∩ S i → S i ∈ 𝓝[E] p →
        partialV E r₀ p = partialV (S i) (r i) p) := by
  classical
  let pick : E → ι := fun p => Classical.choose (hcov p p.property)
  have hpick (p : E) : (p : ℝ × ℝ) ∈ S (pick p) := (Classical.choose_spec (hcov p p.property)).1
  let Ω₀ : ℝ × ℝ → ℝ := fun p => if hp : p ∈ E then Ω (pick ⟨p,hp⟩) p else 0
  let r₀ : ℝ × ℝ → ℝ := fun p => if hp : p ∈ E then r (pick ⟨p,hp⟩) p else 0
  let φ₀ : ℝ × ℝ → ℝ := fun p => if hp : p ∈ E then φ (pick ⟨p,hp⟩) p else 0
  have he (i : ι) : EqOn Ω₀ (Ω i) (E ∩ S i) ∧ EqOn r₀ (r i) (E ∩ S i) ∧
      EqOn φ₀ (φ i) (E ∩ S i) := by
    refine ⟨fun p hp => ?_,fun p hp => ?_,fun p hp => ?_⟩
    · dsimp only [Ω₀]; rw [dite_eq_left hp.1]
      exact (hag (pick ⟨p,hp.1⟩) i).1 ⟨hpick ⟨p,hp.1⟩,hp.2⟩
    · dsimp only [r₀]; rw [dite_eq_left hp.1]
      exact (hag (pick ⟨p,hp.1⟩) i).2.1 ⟨hpick ⟨p,hp.1⟩,hp.2⟩
    · dsimp only [φ₀]; rw [dite_eq_left hp.1]
      exact (hag (pick ⟨p,hp.1⟩) i).2.2 ⟨hpick ⟨p,hp.1⟩,hp.2⟩
  have hlocal (i : ι) (p : ℝ × ℝ) (hp : p ∈ E ∩ S i) (hnh : S i ∈ 𝓝[E] p) :
      ∃ O, IsOpen O ∧ p ∈ O ∧ E ∩ O ⊆ S i := by
    obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnh
    obtain ⟨U,hUO,hU,hpU⟩ := mem_nhds_iff.mp hO
    exact ⟨U,hU,hpU,fun q hq => hsub ⟨hUO hq.2,hq.1⟩⟩
  have hsol : IsDoubleNullSolution k Λ E Ω₀ r₀ φ₀ := by
    apply doubleNullSolution_of_local_models hk hE
    intro p hp
    obtain ⟨i,hpi,hni⟩ := hcov p hp
    obtain ⟨O,hO,hpO,hsub⟩ := hlocal i p ⟨hp,hpi⟩ hni
    have hEO := hE.inter hO
    have hS := Model2.isDoubleNullSolution_mono (hs i) hsub hEO
    refine ⟨E ∩ O,Ω i,r i,φ i,⟨hp,hpO⟩,hS,?_,?_,?_,?_⟩
    · filter_upwards [hO.mem_nhds hpO] with q hq
      exact propext ⟨fun h => h.1,fun h => ⟨h,hq⟩⟩
    · exact fun q hq => (he i).1 ⟨hq.1,hsub hq⟩
    · exact fun q hq => (he i).2.1 ⟨hq.1,hsub hq⟩
    · exact fun q hq => (he i).2.2 ⟨hq.1,hsub hq⟩
  refine ⟨Ω₀,r₀,φ₀,hsol,he,?_⟩
  intro i p hp hni
  obtain ⟨O,hO,hpO,hsub⟩ := hlocal i p hp hni
  have hEO : UniqueDiffOn ℝ (E ∩ O) := hE.inter hO
  have hpEO : p ∈ E ∩ O := ⟨hp.1,hpO⟩
  have e1 := Model2.partialV_subset (inter_subset_left : E ∩ O ⊆ E) hEO hpEO
    (hsol.2.2.2.1.differentiableOn (by norm_num) p hp.1)
  have e2 := Model2.partialV_subset hsub hEO hpEO
    ((hs i).2.2.2.1.differentiableOn (by norm_num) p hp.2)
  have eq : EqOn r₀ (r i) (E ∩ O) := fun q hq => (he i).2.1 ⟨hq.1,hsub hq⟩
  have ed : partialV (E ∩ O) r₀ p = partialV (E ∩ O) (r i) p := by
    unfold partialV
    rw [fderivWithin_congr eq (eq hpEO)]
  exact e1.symm.trans (ed.trans e2)

end CriticalCollapse.Gcc258
