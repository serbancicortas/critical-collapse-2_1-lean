module

public import CriticalCollapse.Proofs.RrChainC.StripMixedChart

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Geom LocRi191 DoubleNull

/-- GT-32 and Definition 6.1. Pull back the available mixed solution
along any increasing source chart whose image lies on the outgoing
cone. In particular the original negative chart can use a half-open
interval while the exterior chart uses a closed interval. -/
theorem strip2G_mixedConeChart {k : ℕ} {Λ uIn t X : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd)
    {J J' : Set ℝ} {χ χi : ℝ → ℝ} (hu : uIn < t)
    (hχ : IsIncrDiffeoOn (k + 1) χ χi J J') (hJ : J' ⊆ Icc t X) :
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let D := (Icc uIn t ×ˢ J) ∩ F ⁻¹' d.domain
    let Ω := fun p => d.lapse (F p)*derivWithin χ J p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    IsDoubleNullSolution k Λ D Ω r φ ∧
    (∀ y ∈ J, (t,y) ∈ D) ∧
    ∀ f : ℝ × ℝ → ℝ, DifferentiableOn ℝ f d.domain → ∀ p ∈ D,
      partialU D (f ∘ F) p = partialU d.domain f (F p) ∧
      partialV D (f ∘ F) p = derivWithin χ J p.2*partialV d.domain f (F p) := by
  intro F D Ω r φ
  let R := Icc uIn t ×ˢ J'
  have hJ' : J'.Nontrivial := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hχ.nontrivial
    exact ⟨χ x,hχ.mapsTo hx,χ y,hχ.mapsTo hy,hxy ∘ hχ.strictMonoOn.injOn hx hy⟩
  have hRK : R ⊆ kM uIn t X := fun p hp =>
    ⟨hp.1.1,hp.1.2,hp.1.2.trans (hJ hp.2).1,(hJ hp.2).2⟩
  have hUnique : UniqueDiffOn ℝ (d.domain ∩ R) := by
    obtain ⟨O,hO,hDO⟩ := d.relativeOpen
    have heq : d.domain ∩ R = R ∩ O := by
      rw [hDO]
      ext p
      exact ⟨fun hp => ⟨hp.2,hp.1.1⟩, fun hp => ⟨⟨hp.2,hRK hp.1⟩,hp.1⟩⟩
    rw [heq]
    exact ((uniqueDiffOn_Icc hu).prod (Calc.uniqueDiffOn_of_ordConnected hχ.ordConnected' hJ')).inter hO
  have hImage : d.domain ∩ R = F '' D := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.1,χi p.2), ⟨⟨hp.2.1,hχ.mapsTo_inv hp.2.2⟩,?_⟩,?_⟩
      · simpa [F,hχ.rightInvOn hp.2.2] using hp.1
      · simp [F,hχ.rightInvOn hp.2.2]
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.2,⟨hp.1.1,hχ.mapsTo hp.1.2⟩⟩
  have hReparam : IsNullReparam (k + 1) id id χ χi univ univ
      (J) (J') D (d.domain ∩ R) :=
    ⟨⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩,
      hχ,fun p hp => ⟨mem_univ _,hp.1.2⟩,hImage⟩
  have hDeriv (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < derivWithin χ (J) p.2 := hχ.derivWithin_pos (by omega) hp.1.2
  have hLapse (p : ℝ × ℝ) (hp : p ∈ D) :
      d.lapse (id p.1,χ p.2) = Ω p /
        (derivWithin id univ p.1 * derivWithin χ (J) p.2) := by
    simp [Ω,F,derivWithin_univ, (hDeriv p hp).ne']
  have hSol := (isDoubleNullSolution_reparam_iff hReparam
    (Ω2 := d.lapse) (Ω2b := Ω) (r := d.radius) (rb := r) (φ := d.scalar) (φb := φ)
    (fun _ _ => rfl) (fun _ _ => rfl) hLapse).mp
    (Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUnique)
  refine ⟨hSol,?_,?_⟩
  · intro y hy
    exact ⟨⟨⟨hu.le,le_rfl⟩,hy⟩,d.contains (Or.inr ⟨rfl,hJ (hχ.mapsTo hy)⟩)⟩
  · intro f hf p hp
    have hFhp : F p ∈ d.domain ∩ R :=
      ⟨hp.2,⟨hp.1.1,hχ.mapsTo hp.1.2⟩⟩
    have h := (partials_of_reparam hReparam.symm (show 1 ≤ k from by have := d.solution.1; omega)
      hSol.2.1 hp).1 (h := f)
    have hpart := h (by change DifferentiableWithinAt ℝ f (d.domain ∩ R) (F p)
                        exact (hf _ hp.2).mono inter_subset_left)
    refine ⟨?_,?_⟩
    · simpa [F,Function.comp_def,derivWithin_univ,Model2.partialU_subset inter_subset_left hUnique hFhp
        (hf _ hp.2)] using hpart.2.1
    · simpa [F,Function.comp_def,Model2.partialV_subset inter_subset_left hUnique hFhp (hf _ hp.2)] using hpart.2.2

end CriticalCollapse.RrChainD
