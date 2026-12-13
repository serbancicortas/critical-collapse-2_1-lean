module

public import CriticalCollapse.Proofs.RrChainC.StripMixedChart

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 DoubleNull

/-- STRIP2-B (STRIP2-CLOSE §2.10, GT-CONT §2.9). Pull back the actual
mixed development on the full compact exterior cone interval. The
closed outgoing edge is contained in the pulled-back solution domain. -/
theorem strip2B_mixedExteriorChart {k : ℕ} {Λ uIn uEnd X2 VEnd VTop : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine a Ωd rd φd)
    {χ χi : ℝ → ℝ} (hu : uIn < uEnd) (hV : VEnd < VTop)
    (hseam : uEnd < χ VEnd) (htop : χ VTop ≤ X2)
    (hχ : IsIncrDiffeoOn (k + 1) χ χi (Icc VEnd VTop) (Icc (χ VEnd) (χ VTop))) :
    let F := fun p : ℝ × ℝ => (p.1, χ p.2)
    let D := (Icc uIn uEnd ×ˢ Icc VEnd VTop) ∩ F ⁻¹' d.domain
    let Ω := fun p => d.lapse (F p) * derivWithin χ (Icc VEnd VTop) p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    IsDoubleNullSolution k Λ D Ω r φ ∧
    (∀ v ∈ Icc VEnd VTop, (uEnd,v) ∈ D) := by
  intro F D Ω r φ
  let R := Icc uIn uEnd ×ˢ Icc (χ VEnd) (χ VTop)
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
      refine ⟨(p.1,χi p.2), ⟨⟨hp.2.1,hχ.mapsTo_inv hp.2.2⟩,?_⟩,?_⟩
      · simpa [F,hχ.rightInvOn hp.2.2] using hp.1
      · simp [F,hχ.rightInvOn hp.2.2]
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.2,⟨hp.1.1,hχ.mapsTo hp.1.2⟩⟩
  have hReparam : IsNullReparam (k + 1) id id χ χi univ univ
      (Icc VEnd VTop) (Icc (χ VEnd) (χ VTop)) D (d.domain ∩ R) :=
    ⟨⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩,
      hχ,fun p hp => ⟨mem_univ _,hp.1.2⟩,hImage⟩
  have hDeriv (p : ℝ × ℝ) (hp : p ∈ D) :
      0 < derivWithin χ (Icc VEnd VTop) p.2 := hχ.derivWithin_pos (by omega) hp.1.2
  have hLapse (p : ℝ × ℝ) (hp : p ∈ D) :
      d.lapse (id p.1,χ p.2) = Ω p /
        (derivWithin id univ p.1 * derivWithin χ (Icc VEnd VTop) p.2) := by
    simp [Ω,F,derivWithin_univ, (hDeriv p hp).ne']
  have hSol := (isDoubleNullSolution_reparam_iff hReparam
    (Ω2 := d.lapse) (Ω2b := Ω) (r := d.radius) (rb := r) (φ := d.scalar) (φb := φ)
    (fun _ _ => rfl) (fun _ _ => rfl) hLapse).mp
    (Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUnique)
  refine ⟨hSol, ?_⟩
  intro v hv
  have hχv := hχ.mapsTo hv
  exact ⟨⟨⟨hu.le,le_rfl⟩,hv⟩,
    d.contains (Or.inr ⟨rfl,hseam.le.trans hχv.1,hχv.2.trans htop⟩)⟩

end CriticalCollapse.RrChainC
