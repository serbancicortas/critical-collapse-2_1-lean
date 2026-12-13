module

public import CriticalCollapse.Proofs.Mgi284.WeightedTruncation
public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the inherited
weighted lower-order bulk is integrable on the full cone, since its regular
prefix has integrable r^-rho centre behavior and the tail is MG-H1-IMP's bulk. -/
theorem mgPsiPrime_weighted_bulk_global_of_inputs {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hu₂ : u₂ ∈ Ico 0 a)
    (hi : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₂ a) volume) :
    IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r 0 a) volume := by
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  let J := fun q : ℝ × ℝ => (3 / 2 : ℝ) * X q + q.2 * partialV U X q
  let G := fun q => J q ^ 2 + X q ^ 2
  let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
  have ha : 0 < a := hu₂.1.trans_lt hu₂.2
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hGc : ContinuousOn G U :=
    (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2).add (hXc.pow 2)
  have hFG : ∀ q ∈ U, F q = q.2 ^ (-ρ) * G q := by
    intro q hq
    have hn : 0 ≤ q.2 := by
      obtain ⟨p,hp,rfl⟩ := hq
      exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
    rcases eq_or_lt_of_le hn with hz | hpos
    · dsimp only [F]; rw [← hz,Real.zero_rpow (by norm_num [ρ] : -ρ ≠ 0)]; simp only [zero_mul]
    · dsimp only [F,G,J]
      rw [psi_deriv_sq_div hΛ hd hDp hv hq hpos,
        bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hpos.le]
      field_simp; rfl
  have hpref := (mgH1Imp_truncation_integral hΛ hd hρ₀ hm hDp hv ha2
    (show (0 : ℝ) ∈ Ico 0 a from ⟨le_rfl,ha⟩) hu₂.1 hu₂.2
    (by norm_num [ρ] : ρ < 1) hGc hFG).1
  have hcover : bondiDomain D r 0 a = truncatedDomain D r 0 u₂ a ∪ bondiDomain D r u₂ a := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases ht : p.1 ≤ u₂
      · exact Or.inl ⟨p,⟨hp.1,ht,hp.2.1,hp.2.2.1⟩,rfl⟩
      · exact Or.inr ⟨p,⟨(lt_of_not_ge ht).le,hp.2⟩,rfl⟩
    · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
      · exact ⟨p,⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt hu₂.2⟩,rfl⟩
      · exact ⟨p,⟨hu₂.1.trans hp.1,hp.2⟩,rfl⟩
  rw [hcover]
  exact hpref.union hi

end CriticalCollapse.Mgi284
