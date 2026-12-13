module

public import CriticalCollapse.Proofs.BnChainE.ExtensionGeometry
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Geom LocRi191 Gcc258 Bnc181

/-- Graph node BND-EXT, restriction of the larger mixed development
. Relative openness supplies the unique
within derivatives on the intersection, including the retained edges. -/
noncomputable def bndExt_restrict
    {k : ℕ} {Λ a c X : ℝ} {datum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hac : a < c) (hcX : c < X)
    (d : BackwardDevelopment k Λ (kM (a-1) c X) (dataM (a-1) c X)
      centerLine datum Ωd rd φd) :
    BackwardDevelopment k Λ (kM a c X) (dataM a c X)
      centerLine datum Ωd rd φd := by
  let K := kM a c X
  have hKK : K ⊆ kM (a-1) c X := fun p hp =>
    ⟨by linarith [hp.1],hp.2⟩
  let O := Classical.choose d.relativeOpen
  have hO := (Classical.choose_spec d.relativeOpen).1
  have hdO := (Classical.choose_spec d.relativeOpen).2
  have hD : d.domain ∩ K = K ∩ O := by
    ext p
    constructor
    · intro h
      have hd : p ∈ O ∩ kM (a-1) c X := hdO ▸ h.1
      exact ⟨h.2,hd.1⟩
    · intro h
      have hd : p ∈ d.domain := hdO.symm ▸ (show p ∈ O ∩ kM (a-1) c X from ⟨h.2,hKK h.1⟩)
      exact ⟨hd,h.1⟩
  have hu : UniqueDiffOn ℝ (d.domain ∩ K) := by
    rw [hD]
    exact (gtContU_uniqueDiff_kM hac hcX).inter hO
  have hA : dataM a c X ⊆ dataM (a-1) c X := by
    rintro p (h | h)
    · exact Or.inl ⟨h.1,by linarith [h.2.1],h.2.2⟩
    · exact Or.inr h
  have hAK : dataM a c X ⊆ K := by
    rintro p (h | h)
    · exact ⟨h.2.1,h.2.2,h.1.le,h.1 ▸ h.2.2.trans hcX.le⟩
    · exact ⟨h.1 ▸ hac.le,h.1.le,h.1 ▸ h.2.1,h.2.2⟩
  refine {
    domain := d.domain ∩ K
    lapse := d.lapse
    radius := d.radius
    scalar := d.scalar
    sub := inter_subset_right
    relativeOpen := ⟨O,hO,by rw [hD,inter_comm]⟩
    past := ⟨inter_subset_right,?_⟩
    contains := fun p hp => ⟨d.contains (hA hp),hAK hp⟩
    solution := Model2.isDoubleNullSolution_mono d.solution inter_subset_left hu
    data := ⟨fun _ hp => d.data.1 (hA hp),
      fun _ hp => d.data.2.1 (hA hp),fun _ hp => d.data.2.2 (hA hp)⟩
    positive := fun p hp => d.positive p hp.1
    centre := ?_ }
  · intro p hp q hq hqp
    exact ⟨d.past.2 p hp.1 q (hKK hq) hqp,hq⟩
  · intro p hp
    obtain ⟨hr,hv,hΩ,hφ⟩ := d.centre p ⟨hp.1.1,hp.2⟩
    refine ⟨hr,?_,hΩ,hφ⟩
    rw [Model2.partialV_subset inter_subset_left hu hp.1
      (d.solution.2.2.2.1.differentiableOn (by simp) _ hp.1.1)]
    exact hv

/-- Graph node BND-EXT, complete mixed-data continuation argument
(review C-3). Construct the larger
maximal development, compare it to the original solution by landed
GT-CONT-U, and establish retained-polygon inclusion by GT-CONT-M.
BND-POSp supplies its lower radius bound without a radius-sign premise.
Only the source DM data and the original solution/data are inputs;
there is no assumed continuation, comparison, compact bound, or inclusion. -/
theorem bndExt_of_mixed_data
    {Λ a c X η c₁ : ℝ} {datum : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ωc rc φc ΩB rB φB : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hac : a < c) (hcX : c < X) (hc₁ : 0 < c₁)
    (hdata : MixedData 3 Λ (a-1) c X η datum XL Ωc rc φc)
    (hs : IsDoubleNullSolution 3 Λ (kM a c X) ΩB rB φB)
    (hcentre : ∀ p ∈ kM a c X ∩ centerLine,
      rB p=0 ∧ partialV (kM a c X) rB p=1/2 ∧ ΩB p=1 ∧ φB p=datum p.1)
    (hcone : ∀ ξ ∈ Icc c X,
      ΩB (c,ξ)=Real.exp (XL ξ).2.1 ∧ rB (c,ξ)=(XL ξ).1 ∧ φB (c,ξ)=(XL ξ).2.2)
    (hsl : ∀ ξ ∈ Icc c X,
      c₁ ≤ derivWithin (fun v => rB (c,v)) (Icc c X) ξ) :
    ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c X) Ωe re φe ∧
      (EqOn Ωe ΩB (bnc04Domain a c X) ∧
        EqOn re rB (bnc04Domain a c X) ∧ EqOn φe φB (bnc04Domain a c X)) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X ∩ centerLine,
        re p=0 ∧ partialV (bnc04Domain (a-σ) c X) re p=1/2 ∧
          Ωe p=1 ∧ φe p=datum p.1) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X, p ∉ centerLine → 0 < re p) ∧
      (∀ ξ ∈ Icc c X, Ωe (c,ξ)=ΩB (c,ξ) ∧ re (c,ξ)=rB (c,ξ) ∧ φe (c,ξ)=φB (c,ξ)) := by
  let K := kM a c X
  let Ωd := fun p => Real.exp (mixedDatum c datum XL p).2.1
  let rd := fun p => (mixedDatum c datum XL p).1
  let φd := fun p => (mixedDatum c datum XL p).2.2
  have hb := Tr215.bndPosp hΛ hac hcX hc₁ hs
    (fun p hp he => hcentre p ⟨hp,he⟩) hsl
  have hpositive : ∀ p ∈ K, p ∉ centerLine → 0 < rB p := by
    intro p hp hoff
    have hgap : 0 < p.2-p.1 := by
      have hne : p.1 ≠ p.2 := hoff
      exact sub_pos.mpr (lt_of_le_of_ne hp.2.2.1 hne)
    exact (mul_pos (lt_min (by norm_num) hc₁) hgap).trans_le (hb p hp).1
  have hBdata : EqOn ΩB Ωd (dataM a c X) ∧
      EqOn rB rd (dataM a c X) ∧ EqOn φB φd (dataM a c X) := by
    have heq : ∀ p ∈ dataM a c X,
        ΩB p=Ωd p ∧ rB p=rd p ∧ φB p=φd p := by
      rintro ⟨u,v⟩ (h | h)
      · change u=v ∧ a ≤ u ∧ u ≤ c at h
        have hpK : (u,v) ∈ K := ⟨h.2.1,h.2.2,h.1.le,by rw [← h.1]; exact h.2.2.trans hcX.le⟩
        obtain ⟨hr,_,hΩ,hφ⟩ := hcentre (u,v) ⟨hpK,h.1⟩
        by_cases he : u=c
        · have hc := hcone v ⟨by rw [← h.1,he],by rw [← h.1]; exact h.2.2.trans hcX.le⟩
          simpa [Ωd,rd,φd,mixedDatum,he] using hc
        · simpa [Ωd,rd,φd,mixedDatum,he] using And.intro hΩ (And.intro hr hφ)
      · have he : u=c := h.1
        have hc := hcone v h.2
        simpa [Ωd,rd,φd,mixedDatum,he] using hc
    exact ⟨fun _ hp => (heq _ hp).1,fun _ hp => (heq _ hp).2.1,fun _ hp => (heq _ hp).2.2⟩
  let old : BackwardDevelopment 3 Λ K (dataM a c X) centerLine datum Ωd rd φd := {
    domain := K, lapse := ΩB, radius := rB, scalar := φB
    sub := Subset.rfl
    relativeOpen := ⟨univ,isOpen_univ,(univ_inter K).symm⟩
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩
    contains := by
      rintro p (h | h)
      · exact ⟨h.2.1,h.2.2,h.1.le,by rw [← h.1]; exact h.2.2.trans hcX.le⟩
      · exact ⟨h.1 ▸ hac.le,h.1.le,h.1 ▸ h.2.1,h.2.2⟩
    solution := hs, data := hBdata, positive := hpositive, centre := hcentre }
  obtain ⟨d,_,_,_,_,_,hinclude⟩ := Rm267.gtContM_of_data hΛ hdata
  let e := bndExt_restrict hac hcX d
  have heq := gtContU_mixed_overlap hΛ e old
  have heq' : ∀ p ∈ d.domain ∩ K,
      d.lapse p=ΩB p ∧ d.radius p=rB p ∧ d.scalar p=φB p := by
    intro p hp
    exact ⟨heq.1 ⟨hp,hp.2⟩,heq.2.1 ⟨hp,hp.2⟩,heq.2.2 ⟨hp,hp.2⟩⟩
  obtain ⟨M,hM⟩ := (isCompact_kM a c X).exists_bound_of_continuousOn hs.2.2.1.continuousOn
  have hKP : IsBPast (kM (a-1) c X) K := by
    refine ⟨fun p hp => ⟨by linarith [hp.1],hp.2⟩,?_⟩
    intro p hp q hq hqp
    exact ⟨hp.1.trans hqp.1,hq.2⟩
  have hcontains : K ⊆ d.domain := by
    apply hinclude K (min (1/2) c₁) M (isCompact_kM a c X) hKP (lt_min (by norm_num) hc₁)
    intro p hp
    have he := heq' p hp.1
    rw [he.1,he.2.1]
    exact ⟨(hb p hp.1.2).1,(le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hM p hp.1.2)⟩
  apply bndExt_of_continued_solution hac hcX d.relativeOpen hcontains d.solution
  · exact ⟨fun p hp => (heq' p ⟨hcontains hp,hp⟩).1,
      fun p hp => (heq' p ⟨hcontains hp,hp⟩).2.1,
      fun p hp => (heq' p ⟨hcontains hp,hp⟩).2.2⟩
  · exact d.centre
  · exact d.positive

end CriticalCollapse.BnChainE
