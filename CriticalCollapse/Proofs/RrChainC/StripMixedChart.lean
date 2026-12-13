module

public import CriticalCollapse.Proofs.RrChainC.StripMixedContinuation
public import CriticalCollapse.Proofs.RrChainC.StripOpenDomain
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 DoubleNull Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10, GT-CONT §2.9):
the available mixed-development rectangle pulls back to the physical V
chart, with the source lapse multiplier and frozen first partials.
The chart can pass through the interpolation region. The conclusion
includes closed-seam and outgoing-edge points. -/
theorem strip2B_mixedChart {k : ℕ} {Λ uIn uEnd X2 VEnd : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine a Ωd rd φd)
    {χ χi : ℝ → ℝ} (hu : uIn < uEnd) (hV : VEnd < 0)
    (hseam : uEnd < χ VEnd) (htop : χ 0 ≤ X2)
    (hχ : IsIncrDiffeoOn (k + 1) χ χi (Icc VEnd 0) (Icc (χ VEnd) (χ 0))) :
    let F := fun p : ℝ × ℝ => (p.1, χ p.2)
    let D := strip2 uIn uEnd VEnd ∩ F ⁻¹' d.domain
    let Ω := fun p => d.lapse (F p) * derivWithin χ (Icc VEnd 0) p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    IsDoubleNullSolution k Λ D Ω r φ ∧
    D ⊆ closure (interior D) ∧
    (∀ p ∈ D, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ D) ∧
    (∀ v ∈ Icc VEnd 0, (uEnd,v) ∈ D) ∧
    (∀ p ∈ D, 0 < r p) ∧
    ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f d.domain → ∀ p ∈ D,
      partialU D (f ∘ F) p = partialU d.domain f (F p) ∧
      partialV D (f ∘ F) p =
        derivWithin χ (Icc VEnd 0) p.2 * partialV d.domain f (F p) := by
  intro F D Ω r φ
  let R := Icc uIn uEnd ×ˢ Icc (χ VEnd) (χ 0)
  have htopLt := hχ.strictMonoOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
  have hRK : R ⊆ kM uIn uEnd X2 := fun p hp =>
    ⟨hp.1.1,hp.1.2,hp.1.2.trans (hseam.le.trans hp.2.1),hp.2.2.trans htop⟩
  have hUnique : UniqueDiffOn ℝ (d.domain ∩ R) := by
    obtain ⟨O,hO,hDO⟩ := d.relativeOpen
    have heq : d.domain ∩ R = R ∩ O := by
      rw [hDO]
      ext p
      exact ⟨fun hp => ⟨hp.2,hp.1.1⟩, fun hp => ⟨⟨hp.2,hRK hp.1⟩,hp.1⟩⟩
    rw [heq]
    exact ((uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc htopLt)).inter hO
  have hImage : d.domain ∩ R = F '' D := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.1,χi p.2), ⟨⟨hp.2.1.1,hp.2.1.2,hχ.mapsTo_inv hp.2.2⟩,?_⟩,?_⟩
      · simpa [F,hχ.rightInvOn hp.2.2] using hp.1
      · simp [F,hχ.rightInvOn hp.2.2]
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.2,⟨⟨hp.1.1,hp.1.2.1⟩,hχ.mapsTo hp.1.2.2⟩⟩
  have hReparam : IsNullReparam (k + 1) id id χ χi univ univ
      (Icc VEnd 0) (Icc (χ VEnd) (χ 0)) D (d.domain ∩ R) :=
    ⟨⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩,
      hχ,fun p hp => ⟨mem_univ _,hp.1.2.2⟩,hImage⟩
  have hDeriv (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < derivWithin χ (Icc VEnd 0) p.2 := hχ.derivWithin_pos (by omega) hp.1.2.2
  have hLapse (p : ℝ × ℝ) (hp : p ∈ D) :
      d.lapse (id p.1,χ p.2) = Ω p /
        (derivWithin id univ p.1 * derivWithin χ (Icc VEnd 0) p.2) := by
    simp [Ω,F,derivWithin_univ, (hDeriv p hp).ne']
  have hSol := (isDoubleNullSolution_reparam_iff hReparam
    (Ω2 := d.lapse) (Ω2b := Ω) (r := d.radius) (rb := r) (φ := d.scalar) (φb := φ)
    (fun _ _ => rfl) (fun _ _ => rfl) hLapse).mp
    (Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUnique)
  have hInterior : D ⊆ closure (interior D) := by
    obtain ⟨O,hO,hDO⟩ := d.relativeOpen
    let S := strip2 uIn uEnd VEnd
    have hEq : D = S ∩ F ⁻¹' O := by
      ext p
      have hf : p ∈ S → F p ∈ R := fun hp =>
        ⟨⟨hp.1,hp.2.1⟩,hχ.mapsTo hp.2.2⟩
      change p ∈ S ∧ F p ∈ d.domain ↔ p ∈ S ∧ F p ∈ O
      rw [hDO]
      exact ⟨fun hp => ⟨hp.1,hp.2.1⟩,fun hp => ⟨hp.1,hp.2,hRK (hf hp.1)⟩⟩
    have hFc : ContinuousOn F S :=
      continuous_fst.continuousOn.prodMk
        (hχ.contDiffOn.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2.2)
    obtain ⟨U,hU,hpre⟩ := continuousOn_iff'.mp hFc O hO
    have hE : D = U ∩ S := by rw [hEq, inter_comm S]; exact hpre
    intro p hp
    exact closure_mono (interior_mono inter_subset_left)
      ((strip2B_openStripGeometry hu hV ⟨U,hU,hE⟩ (Subset.rfl : S ⊆ S)).2 ⟨hp,hp.1⟩)
  refine ⟨hSol,hInterior,strip2B_mixedPastRectangle hχ.strictMonoOn.monotoneOn hseam.le d.past,?_,?_,?_⟩
  · intro v hv
    have hχv := hχ.mapsTo hv
    exact ⟨⟨hu.le,le_rfl,hv⟩,d.contains (Or.inr ⟨rfl,hseam.le.trans hχv.1,hχv.2.trans htop⟩)⟩
  · intro p hp
    exact d.positive (F p) hp.2 (ne_of_lt (hp.1.2.1.trans_lt
      (hseam.trans_le (hχ.mapsTo hp.1.2.2).1)))
  · intro f hf p hp
    have hFhp : F p ∈ d.domain ∩ R :=
      ⟨hp.2,⟨⟨hp.1.1,hp.1.2.1⟩,hχ.mapsTo hp.1.2.2⟩⟩
    have h := (partials_of_reparam hReparam.symm (show 1 ≤ k from by have := d.solution.1; omega)
      hSol.2.1 hp).1 (h := f)
    have hpart := h (by change DifferentiableWithinAt ℝ f (d.domain ∩ R) (F p)
                        exact (hf _ hp.2).mono inter_subset_left)
    refine ⟨?_,?_⟩
    · simpa [F,Function.comp_def,derivWithin_univ,Model2.partialU_subset inter_subset_left hUnique hFhp
        (hf _ hp.2)] using hpart.2.1
    · simpa [F,Function.comp_def,Model2.partialV_subset inter_subset_left hUnique hFhp (hf _ hp.2)] using hpart.2.2

end CriticalCollapse.RrChainC
