module

public import CriticalCollapse.Proofs.Mgi284.SharpPointwise

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: on the compact
regular prefix, each r-weighted square integral of a continuous Bondi field is
uniformly bounded. Applied to w_r and X_r, this supplies the prefix H2 constants. -/
theorem mgPsiPrime_compact_slice_bound {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (bondiImage D r a)) :
    ∃ C > 0, ∀ t ∈ Icc 0 u₂,
      (∫ y in (0 : ℝ)..r (t,a), y * f (uB D r t,y) ^ 2) ≤ C := by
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
  refine ⟨M ^ 4 + 1,by positivity,?_⟩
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
  have hfc := ((hf.mono hsub).comp (continuousOn_const.prodMk continuousOn_id) hsec)
  have hi : IntervalIntegrable (fun y => y * f (uB D r t,y) ^ 2) volume 0 (r (t,a)) :=
    (continuousOn_id.mul (hfc.pow 2)).intervalIntegrable_of_Icc hb
  have hh := intervalIntegral.integral_mono_on hb hi (intervalIntegrable_const (c := M ^ 3)) (fun y hy => ?_)
  swap
  · have hfn : |f (uB D r t,y)| ≤ M := by
      simpa only [Real.norm_eq_abs] using (hCf _ (hsec hy)).trans hCfM
    have hfsq : f (uB D r t,y) ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hfn 2
    have hm := mul_le_mul (hy.2.trans hrM) hfsq (sq_nonneg _) hM
    (convert hm using 1; ring)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hs := mul_le_mul_of_nonneg_right hrM (pow_nonneg hM 3)
  nlinarith only [hh,hs]

end CriticalCollapse.Mgi284
