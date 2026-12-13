module

public import CriticalCollapse.Proofs.Mgi284.SharpCompactSlice

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the radial
integral of a continuous density is uniformly bounded on the compact regular
prefix. This applies to both source psi slice-energy densities. -/
theorem mgPsiPrime_compact_integral_bound {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (bondiImage D r a)) :
    ∃ C > 0, ∀ t ∈ Icc 0 u₂, |∫ y in (0 : ℝ)..r (t,a), f (uB D r t,y)| ≤ C := by
  let U := bondiImage D r a
  let K := truncatedDomain D r 0 u₂ a
  have ha : 0 < a := hu₂.1.trans_lt hu₂.2
  have hK : IsCompact K := Mgi257.truncatedDomain_isCompact hd hΛ hDp (by norm_num) hu₂.2 le_rfl
  have hsub : K ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,mem_deltaP_iff.mpr ⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt hu₂.2⟩,rfl⟩
  obtain ⟨Cf,hCf⟩ := hK.exists_bound_of_continuousOn (hf.mono hsub)
  obtain ⟨Cr,hCr⟩ := hK.exists_bound_of_continuousOn (continuousOn_snd : ContinuousOn (fun q : ℝ × ℝ => q.2) K)
  let M := max 1 (max Cf Cr)
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hCfM : Cf ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hCrM : Cr ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M ^ 2 + 1,by positivity,?_⟩
  intro t ht
  have htI : t ∈ Ico 0 a := ⟨ht.1,ht.2.trans_lt hu₂.2⟩
  have hb : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp htI ⟨htI.2.le,le_rfl⟩)).1
  have hsec : MapsTo (fun y : ℝ => (uB D r t,y)) (Icc 0 (r (t,a))) K := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv (show (0 : ℝ) ∈ Ico 0 a from ⟨le_rfl,ha⟩) htI hy
    have hp' := mem_deltaP_iff.mp hp
    exact ⟨(t,v),⟨ht.1,ht.2,hp'.2.1,hp'.2.2.1⟩,he⟩
  have hrM : r (t,a) ≤ M := by
    have hh := hCr _ (hsec ⟨hb,le_rfl⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg hb] at hh
    exact hh.trans hCrM
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := r (t,a)) (C := M) (f := fun y => f (uB D r t,y)) (fun y hy => ?_)
  swap
  · rw [uIoc_of_le hb] at hy
    exact (hCf _ (hsec ⟨hy.1.le,hy.2⟩)).trans hCfM
  have hh' : |∫ y in (0 : ℝ)..r (t,a), f (uB D r t,y)| ≤ M * r (t,a) := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hb] using hh
  have hs := mul_le_mul_of_nonneg_left hrM hM
  nlinarith only [hh',hs]

end CriticalCollapse.Mgi284
