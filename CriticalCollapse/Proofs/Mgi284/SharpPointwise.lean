module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier
public import CriticalCollapse.Proofs.Mgi257.Domain

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the pointwise
improved estimate extends to the full cone by compactness of the regular remainder.
The weighted form includes the centre; the negative-power form is off the centre.
This is the pointwise clause only, with the inherited IMP clause as input. -/
theorem mgPsiPrime_sharp_pointwise_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₂ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At) :
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, 0 < Asharp ∧ 0 < Atsharp ∧
      (∀ q ∈ bondiDomain D r 0 a,
        |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ Asharp + Atsharp) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |bondiX D r φ a q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) := by
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let G := fun q : ℝ × ℝ => q.2 ^ (1 - (1 / 100 : ℝ) / 2) * X q
  let K := truncatedDomain D r 0 u₂ a
  have ha : 0 < a := hu₂.1.trans_lt hu₂.2
  have hK : IsCompact K := Mgi257.truncatedDomain_isCompact hd hΛ hDp (by norm_num) hu₂.2 le_rfl
  have hsub : K ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,mem_deltaP_iff.mpr ⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt hu₂.2⟩,rfl⟩
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hGc : ContinuousOn G U :=
    (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by norm_num))).mul hXc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hGc.mono hsub)
  let Asharp := max A C
  have hA' : A ≤ Asharp := le_max_left _ _
  have hpoint : ∀ q ∈ bondiDomain D r 0 a, |G q| ≤ Asharp + At := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases ht : p.1 ≤ u₂
    · have hq : chartMap (uB D r) r p ∈ K := ⟨p,⟨hp.1,ht,hp.2.1,hp.2.2.1⟩,rfl⟩
      have hh := hC _ hq
      rw [Real.norm_eq_abs] at hh
      exact hh.trans ((le_max_right A C).trans (by dsimp only [Asharp]; linarith))
    · have hq : chartMap (uB D r) r p ∈ bondiDomain D r u₂ a :=
        ⟨p,⟨(lt_of_not_ge ht).le,hp.2⟩,rfl⟩
      exact ((himp _ hq).1.trans (himp _ hq).2).trans (add_le_add hA' le_rfl)
  refine ⟨Asharp,hA',At,le_rfl,hA.trans_le hA',hAt,hpoint,?_⟩
  intro q hq hpos
  have hh := hpoint q hq
  dsimp only [G] at hh
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hh
  have hp : q.2 ^ (-1 + (1 / 100 : ℝ) / 2) * q.2 ^ (1 - (1 / 100 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  have hs := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hpos.le (-1 + (1 / 100 : ℝ) / 2))
  rw [← mul_assoc,hp,one_mul] at hs
  simpa only [mul_comm] using hs

end CriticalCollapse.Mgi284
