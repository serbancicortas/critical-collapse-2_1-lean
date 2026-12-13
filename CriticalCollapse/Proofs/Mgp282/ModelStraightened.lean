module

public import CriticalCollapse.Proofs.Mgp282.ModelInterior
public import CriticalCollapse.Proofs.Mgp282.ModelWeak
public import CriticalCollapse.Proofs.Mgp282.StraightenedWeak

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 MeasureTheory

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L630–633): the source
model transport equation becomes the weak time equation for ∂rΨ in the
constructed straightening chart. No regularity of ∂rΨ beyond continuity
is assumed. -/
lemma mgPsiRegStepE_straightened {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let V := timeLabelMap D r '' (P \ centerLine)
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    let χ := flowMap (straighteningRadius D P r)
    ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ interior V →
      -(∫ p, g (χ p) * fderiv ℝ ζ p (1,0)) =
        ∫ p, (sourceH Λ U gb gam X w (χ p) / 2) * ζ p := by
  dsimp only
  let V := timeLabelMap D r '' (P \ centerLine)
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let g := partialV U (psi U w)
  let ρ := straighteningRadius D P r
  let χ := flowMap ρ
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  obtain ⟨hb,hmi,hl,hr,hχ,hψ⟩ := straightening_interior hΛ h hP hpast hv hSU
  obtain ⟨hbFull,-,-,hχFull,-⟩ := straightening_regular hΛ h hP hpast hv
  have hρ : ContDiffOn ℝ 2 ρ V := hχFull.snd
  have hρd := hρ.differentiableOn (by norm_num)
  have hgb : ContDiffOn ℝ 1 gb (interior U) :=
    (hA.2.2.2.1.1.of_le (by norm_num)).mono interior_subset
  have heρu : ∀ p ∈ interior V, partialU (interior V) ρ p = partialU V ρ p :=
    fun p hp => Model2.partialU_subset interior_subset isOpen_interior.uniqueDiffOn hp
      (hρd p (interior_subset hp))
  have heρr : ∀ p ∈ interior V, partialV (interior V) ρ p = partialV V ρ p :=
    fun p hp => Model2.partialV_subset interior_subset isOpen_interior.uniqueDiffOn hp
      (hρd p (interior_subset hp))
  have hegb : ∀ q ∈ interior U, partialV (interior U) gb q = partialV U gb q :=
    fun q hq => Model2.partialV_subset interior_subset isOpen_interior.uniqueDiffOn hq
      (hA.2.2.2.1.1.differentiableOn (by norm_num) q (interior_subset hq))
  have hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ interior U →
      (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
        partialV (interior U) gb q / 2 * τ q)) =
        ∫ q, (sourceH Λ U gb gam X w q / 2) * τ q := by
    intro τ hc hs ht
    let τ' : TestFunction (⟨interior U,isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ :=
      ⟨τ,hc,hs,ht⟩
    have he := mgPsiRegStepE_weak hΛ h hf hP hpast hv hSU τ'
    have heL : (fun q => g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
        partialV (interior U) gb q / 2 * τ q)) =
        fun q => g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
          partialV U gb q / 2 * τ q) := by
      funext q
      by_cases hq : q ∈ interior U
      · rw [hegb q hq]
      · have hz : τ q = 0 := image_eq_zero_of_notMem_tsupport (fun he => hq (ht he))
        simp only [hz,mul_zero,add_zero]
    rw [heL]
    exact he
  intro ζ hζ hs ht
  apply flowMap_weak_straightening isOpen_interior isOpen_interior (hρ.mono interior_subset) hgb
    (hA.1.2.2.mono interior_subset) ((hA.2.2.1.div_const 2).mono interior_subset)
    hb (hψ.of_le (by norm_num)) hmi hl hr
    (fun p hp => by rw [heρr p hp]; exact
      (straightening_partials hΛ h hP hpast hv hSU p (interior_subset hp)).2.2)
    (fun p hp => by rw [heρu p hp]; exact
      (straightening_partials hΛ h hP hpast hv hSU p (interior_subset hp)).1)
    hw hζ hs ht

end CriticalCollapse.Mgp282
