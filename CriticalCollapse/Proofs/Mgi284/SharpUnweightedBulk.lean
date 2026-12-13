module

public import CriticalCollapse.Proofs.Mgi284.SharpBulk
public import CriticalCollapse.Proofs.Mgi284.ConeRestriction

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the full-cone
unweighted H1 bulk is integrable whenever the weighted improved bulk is.
The multiplier r^rho is bounded by the initial outer radius to that power. -/
theorem mgPsiPrime_unweighted_bulk_of_weighted {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hi : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r 0 a) volume) :
    IntegrableOn (fun q : ℝ × ℝ =>
      partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3) (bondiDomain D r 0 a) volume := by
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
  let Fw := fun q => q.2 ^ (-ρ) * F q
  let S := bondiDomain D r 0 a
  have hu0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl,ha⟩
  have hmS : MeasurableSet S := mgH2_bondiDomain_measurable hΛ hd hDp hu0
  have hrad : ∀ q ∈ S, 0 ≤ q.2 ∧ q.2 ≤ r (0,a) := by
    rintro _ ⟨⟨t,v⟩,hp,rfl⟩
    have hpD : (t,v) ∈ deltaP a := mem_deltaP_iff.mpr hp
    have hdec := radius_decreasing hd hΛ hDp hv hu0 hρ₀ hm ha2 ⟨hp.1,hp.2.2.2⟩ hp.2.1 hp.2.2.1
    have hinit := (radius_slice_strictMono hd hDp hv hu0).monotoneOn
      ⟨hp.1.trans hp.2.1,hp.2.2.1⟩ ⟨ha.le,le_rfl⟩ hp.2.2.1
    exact ⟨(hd.2.2.2.2.2.2.1 (t,v) (hDp hpD)).1,hdec.trans hinit⟩
  have hpc : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ ρ) S :=
    continuousOn_snd.rpow_const (fun _ _ => Or.inr (by norm_num [ρ]))
  have hpbound : ∀ᵐ q ∂volume.restrict S, ‖q.2 ^ ρ‖ ≤ r (0,a) ^ ρ :=
    ae_restrict_of_forall_mem hmS (fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hrad q hq).1 ρ)]
      exact Real.rpow_le_rpow (hrad q hq).1 (hrad q hq).2 (by norm_num [ρ]))
  have hint : IntegrableOn (fun q => q.2 ^ ρ * Fw q) S volume :=
    hi.bdd_mul (hpc.aestronglyMeasurable hmS) hpbound
  apply hint.congr_fun (fun q hq => ?_) hmS
  rcases eq_or_lt_of_le (hrad q hq).1 with hz | hpos
  · dsimp only [Fw,F]
    rw [← hz]
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0),div_zero,zero_add,mul_zero]
  · have hp : q.2 ^ ρ * q.2 ^ (-ρ) = 1 := by rw [← Real.rpow_add hpos]; simp only [add_neg_cancel,Real.rpow_zero]
    dsimp only [Fw]
    rw [← mul_assoc,hp,one_mul]

end CriticalCollapse.Mgi284
