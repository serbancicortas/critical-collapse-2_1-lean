module

public import CriticalCollapse.Proofs.Mgi284.WeightedTruncation
public import CriticalCollapse.Proofs.Mgi284.ConeRestriction
public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L513–514: a nonnegative weighted
bulk on any generator truncation is bounded by its inherited whole-cone bulk. -/
theorem mgH2_weighted_bulk_restrict {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    (hρ : ρ < 1) {F G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, F q = q.2 ^ (-ρ) * G q)
    (hi : IntegrableOn F (bondiDomain D r u₀ a) volume)
    (hn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y)) ≤
        ∫ q in bondiDomain D r u₀ a, F q := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hrs : r (u₀,a) ∈ Ioc 0 (r (u₀,a)) := ⟨hr₁.1.trans_le hr₁.2,le_rfl⟩
  have h1out : u₁ ≤ generatorV hd hDp hv hu (r (u₀,a)) ⟨hrs.1.le,hrs.2⟩ := by
    rw [generatorV_outer hd hDp hv hu]; exact h1a.le
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hRo := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1out
  have hi1 := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hG (fun q hq _ => hFG q hq)
  have hi2 := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1out
    hρ hG (fun q hq _ => hFG q hq)
  have hlocal := intervalIntegral.integral_mono_on hs01 hi1 hi2 (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hio := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1out
      hρ hG (fun q hq _ => hFG q hq) ht
    have hout := generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht
    apply intervalIntegral.integral_mono_interval le_rfl (hR.1 t ht).2.1
      ((hR.1 t ht).2.2.2.trans_eq hout.symm) _ hio
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,ht.2.trans_lt h1a⟩
      ⟨hy.1.le,hy.2.trans_eq hout⟩
    have hp' := mem_deltaP_iff.mp hp
    exact hn _ ⟨(t,v),⟨ht.1,hp'.2.1,hp'.2.2.1,ht.2.trans_lt h1a⟩,he⟩
  have htint := mgH1Imp_truncation_integral hΛ hd hρ₀ hm hDp hv ha2 hu h01 h1a hρ hG hFG
  rw [← htint.2] at hlocal
  exact hlocal.trans (setIntegral_mono_set hi
    (ae_restrict_of_forall_mem (mgH2_bondiDomain_measurable hΛ hd hDp hu) hn)
    (Eventually.of_forall (by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt h1a⟩,rfl⟩)))

end CriticalCollapse.Mgi284
