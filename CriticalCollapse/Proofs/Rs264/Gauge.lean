module

public import CriticalCollapse.Proofs.GAb1.Gauge
public import CriticalCollapse.Proofs.C3Gauge.Restrictions
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt GAb1

/-- Graph node GT-CT-RS: the local
model chart maps each smaller closed restart triangle onto its endpoint triangle. -/
theorem gtCtRs_chartTriangle {m : ℕ} {a b c : ℝ} {h hi : ℝ → ℝ}
    (hI : IsIncrDiffeoOn m h hi (Icc a c) (h '' Icc a c))
    (hab : a < b) (hbc : b ≤ c) (ha : h a = 0) :
    (fun p : ℝ × ℝ => (h p.1,h p.2)) '' centreTriangle a b =
      centreTriangle 0 (h b) := by
  have hsub : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc
  have hm := hI.strictMonoOn.mono hsub
  have him := (hI.contDiffOn.continuousOn.mono hsub).image_Icc_of_monotoneOn
    hab.le hm.monotoneOn
  rw [ha] at him
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hu : q.1 ∈ Icc a b := ⟨hq.1,hq.2.1.trans hq.2.2⟩
    have hv : q.2 ∈ Icc a b := ⟨hq.1.trans hq.2.1,hq.2.2⟩
    refine ⟨?_,hm.monotoneOn hu hv hq.2.1,
      hm.monotoneOn hv ⟨hab.le,le_rfl⟩ hq.2.2⟩
    simpa only [ha] using hm.monotoneOn ⟨le_rfl,hab.le⟩ hu hq.1
  · intro hp
    obtain ⟨u,hu,heu⟩ := him.symm ▸
      (show p.1 ∈ Icc 0 (h b) from ⟨hp.1,hp.2.1.trans hp.2.2⟩)
    obtain ⟨v,hv,hev⟩ := him.symm ▸
      (show p.2 ∈ Icc 0 (h b) from ⟨hp.1.trans hp.2.1,hp.2.2⟩)
    refine ⟨(u,v),⟨hu.1,?_,hv.2⟩,Prod.ext heu hev⟩
    exact (hm.le_iff_le hu hv).mp (by simpa only [heu,hev] using hp.2.1)

/-- Graph node GT-CT-RS (605): relative
openness of a restart subdomain is preserved by its increasing interval chart. -/
theorem gtCtRs_chartOpen {m : ℕ} {a b c : ℝ} {h hi : ℝ → ℝ}
    {E : Set (ℝ × ℝ)}
    (hI : IsIncrDiffeoOn m h hi (Icc a c) (h '' Icc a c))
    (hab : a < b) (hbc : b ≤ c) (ha : h a = 0)
    (hE : E ⊆ centreTriangle a b)
    (ho : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ E = U ∩ centreTriangle a b) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      (fun p : ℝ × ℝ => (h p.1,h p.2)) '' E = V ∩ centreTriangle 0 (h b) := by
  let F := fun p : ℝ × ℝ => (h p.1,h p.2)
  let G := fun p : ℝ × ℝ => (hi p.1,hi p.2)
  have him := gtCtRs_chartTriangle hI hab hbc ha
  have hbox : centreTriangle a b ⊆ Icc a c ×ˢ Icc a c := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbc⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.trans hbc⟩⟩
  have R : IsNullReparam m h hi h hi (Icc a c) (h '' Icc a c)
      (Icc a c) (h '' Icc a c) (centreTriangle a b) (centreTriangle 0 (h b)) :=
    ⟨hI,hI,hbox,him.symm⟩
  have hG : ContinuousOn G (centreTriangle 0 (h b)) :=
    (hI.contDiffOn_inv.continuousOn.comp continuous_fst.continuousOn
      (fun p hp => (R.mem hp).2.2.1)).prodMk
    (hI.contDiffOn_inv.continuousOn.comp continuous_snd.continuousOn
      (fun p hp => (R.mem hp).2.2.2))
  obtain ⟨U,hU,hEU⟩ := ho
  obtain ⟨V,hV,hVU⟩ := continuousOn_iff'.mp hG U hU
  refine ⟨V,hV,?_⟩
  rw [← hVU]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hqQ := hE hq
    have he := (R.mem_image hqQ).2
    exact ⟨by change (hi (h q.1),hi (h q.2)) ∈ U; rw [he]; exact (hEU ▸ hq).1,
      (R.mem_image hqQ).1⟩
  · rintro ⟨hpU,hpQ⟩
    refine ⟨G p,?_,(R.mem hpQ).2.1⟩
    rw [hEU]
    exact ⟨hpU,(R.mem hpQ).1⟩

/-- Graph node GT-CT-RS: pull a model
solution back through the actual C3 chart; all regularity and mass derivatives
remain within their respective closed triangles. -/
theorem gtCtRs_pullback {Λ a b c V : ℝ} {h hi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hI : IsIncrDiffeoOn 3 h hi (Icc a c) (h '' Icc a c))
    (hab : a < b) (hbc : b ≤ c) (ha : h a = 0) (hV : h b ≤ V)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle 0 V) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle 0 V) centerLine Ω r) :
    let Ωb := fun p : ℝ × ℝ => Ω (h p.1,h p.2) *
      (derivWithin h (Icc a c) p.1 * derivWithin h (Icc a c) p.2)
    let rb := fun p : ℝ × ℝ => r (h p.1,h p.2)
    let φb := fun p : ℝ × ℝ => φ (h p.1,h p.2)
    IsDoubleNullSolution 2 Λ (centreTriangle a b) Ωb rb φb ∧
    HasRegularCentreOn Λ (centreTriangle a b) centerLine Ωb rb := by
  dsimp only
  have hbox : centreTriangle a b ⊆ Icc a c ×ˢ Icc a c := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbc⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.trans hbc⟩⟩
  have hbp : 0 < h b := by
    have hh := hI.strictMonoOn ⟨le_rfl,hab.le.trans hbc⟩ ⟨hab.le,hbc⟩ hab
    linarith
  have R : IsNullReparam 3 h hi h hi (Icc a c) (h '' Icc a c)
      (Icc a c) (h '' Icc a c) (centreTriangle a b) (centreTriangle 0 (h b)) :=
    ⟨hI,hI,hbox,(gtCtRs_chartTriangle hI hab hbc ha).symm⟩
  have hsub : centreTriangle 0 (h b) ⊆ centreTriangle 0 V :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hV⟩
  have hs' := Model2.isDoubleNullSolution_mono hs hsub (uniqueDiffOn_centreTriangle hbp)
  have hc' := C3Gauge.loc4Gauge_regularCentre_restrict hs hc hsub (uniqueDiffOn_centreTriangle hbp)
  have hΩ : ∀ p ∈ centreTriangle a b, Ω (h p.1,h p.2) =
      (Ω (h p.1,h p.2) * (derivWithin h (Icc a c) p.1 * derivWithin h (Icc a c) p.2)) /
        (derivWithin h (Icc a c) p.1 * derivWithin h (Icc a c) p.2) := by
    intro p hp
    exact (mul_div_cancel_right₀ _ (mul_ne_zero
      (hI.derivWithin_pos (by norm_num) (hbox hp).1).ne'
      (hI.derivWithin_pos (by norm_num) (hbox hp).2).ne')).symm
  have hbsol := (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl) hΩ).mp hs'
  refine ⟨hbsol,?_,?_,?_⟩
  · intro p hp
    exact hc'.1 _ ⟨(R.mem_image hp.1).1,congrArg h hp.2⟩
  · intro p hp
    exact hc'.2.1 _ ⟨(R.mem_image hp.1).1,fun he =>
      hp.2 (hI.strictMonoOn.injOn (hbox hp.1).1 (hbox hp.1).2 he)⟩
  · intro p hp
    have hm := (hawkingMass_sign_reparam R (fun _ _ => rfl) (fun _ _ => rfl) hΩ hbsol hp.1).1
    exact hm.symm.trans (hc'.2.2 _ ⟨(R.mem_image hp.1).1,congrArg h hp.2⟩)

end CriticalCollapse.Rs264
