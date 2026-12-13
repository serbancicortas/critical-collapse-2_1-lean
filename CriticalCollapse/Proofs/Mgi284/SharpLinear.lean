module

public import CriticalCollapse.Proofs.Mgi284.SharpPointwise

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134 and H4MG-CLOSE
L155: choose common global A-sharp and Atilde-sharp for both |r X| and the
improved X bound, by compactness of the regular prefix and the inherited tails. -/
theorem mgPsiPrime_sharp_scalar_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (hlin : ∀ q ∈ bondiDomain D r u₂ a, |q.2 * bondiX D r φ a q| ≤ A / 2)
    (himp : ∀ q ∈ bondiDomain D r u₂ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At) :
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, 0 < Asharp ∧ 0 < Atsharp ∧
      (∀ q ∈ bondiDomain D r 0 a, |q.2 * bondiX D r φ a q| ≤ Asharp ∧
        |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ Asharp + Atsharp) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |bondiX D r φ a q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) := by
  obtain ⟨Aw,hAw,Atw,hAtw,hAw0,hAtw0,hweighted,hoff⟩ :=
    mgPsiPrime_sharp_pointwise_of_inputs hΛ hd hDp hv hu₂ hA hAt himp
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let G := fun q : ℝ × ℝ => q.2 * X q
  let K := truncatedDomain D r 0 u₂ a
  have ha : 0 < a := hu₂.1.trans_lt hu₂.2
  have hK : IsCompact K := Mgi257.truncatedDomain_isCompact hd hΛ hDp (by norm_num) hu₂.2 le_rfl
  have hsub : K ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,mem_deltaP_iff.mpr ⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt hu₂.2⟩,rfl⟩
  have hGc : ContinuousOn G U := continuousOn_snd.mul
    (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hGc.mono hsub)
  let Asharp := max Aw C
  have hAw' : Aw ≤ Asharp := le_max_left _ _
  have hA' : A ≤ Asharp := hAw.trans hAw'
  have hB : Aw + Atw ≤ Asharp + Atw := add_le_add hAw' le_rfl
  have hlinear : ∀ q ∈ bondiDomain D r 0 a, |G q| ≤ Asharp := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases ht : p.1 ≤ u₂
    · have hq : chartMap (uB D r) r p ∈ K := ⟨p,⟨hp.1,ht,hp.2.1,hp.2.2.1⟩,rfl⟩
      have hh := hC _ hq
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (le_max_right Aw C)
    · have hq : chartMap (uB D r) r p ∈ bondiDomain D r u₂ a :=
        ⟨p,⟨(lt_of_not_ge ht).le,hp.2⟩,rfl⟩
      exact (hlin _ hq).trans (by linarith only [hA,hA'])
  refine ⟨Asharp,hA',Atw,hAtw,hAw0.trans_le hAw',hAtw0,
    (fun q hq => ⟨hlinear q hq,(hweighted q hq).trans hB⟩),?_⟩
  intro q hq hpos
  exact (hoff q hq hpos).trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hpos.le _))

end CriticalCollapse.Mgi284
