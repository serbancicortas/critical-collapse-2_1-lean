module

public import CriticalCollapse.Proofs.BnChainD.BulkRadiusConstraints
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Bnc181.Assembly

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Bnc181 GtCt14 GGGou2 Loc4b

/-- Graph node BNC09-07. Restrict the equations
to the closed bulk of each retained polygon. The third-radius and
mixed-scalar rows needed by transport follow there from its second
physical jets. The points on the starting characteristic keep the
same within-domain jets after restriction. -/
theorem bnc0907_moving_bulk_rows_of_second_bounds {Λ mΩ mᵣ δ C : ℝ}
    (hδ : 0 < δ) (hΩpos : 0 < mΩ) (hrpos : 0 < mᵣ) (hC : 0 ≤ C) :
    ∃ B ≥ C, ∀ {a c X : ℝ}, a < c → a + δ/2 < X →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := bnc04Domain a c X
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ D, mᵣ * (p.2-p.1) ≤ r p ∧ mΩ ≤ Ω p) →
      JetDist 2 D Ω (fun _ => 0) C →
      JetDist 2 D r (fun _ => 0) C →
      JetDist 2 D φ (fun _ => 0) C →
      ∀ p ∈ D, δ/2 ≤ p.2-p.1 →
        |partialU D (partialU D (partialU D r)) p| ≤ B ∧
        |partialU D (partialV D (partialV D r)) p| ≤ B ∧
        |partialU D (partialV D (partialV D φ)) p| ≤ B := by
  let ρ := mᵣ * (δ/2)
  have hρ : 0 < ρ := mul_pos hrpos (half_pos hδ)
  obtain ⟨B,hCB,hB⟩ := bnc0907_bulk_constraint_rows (Λ := Λ) hΩpos hρ hC
  refine ⟨B,hCB,?_⟩
  intro a c X hac haX Ω r φ D hs hlower hΩ hr hφ
  let gap : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  let S := D ∩ gap ⁻¹' Ici (δ/2)
  have hSD : S ⊆ D := inter_subset_left
  have hconvD : Convex ℝ D := by
    let f : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    let g : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    have he : D = (f ⁻¹' Icc a c ∩ gap ⁻¹' Ici 0) ∩ g ⁻¹' Iic X := by
      ext p
      change (a ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ X) ↔
        ((a ≤ p.1 ∧ p.1 ≤ c) ∧ 0 ≤ p.2-p.1) ∧ p.2 ≤ X
      constructor
      · rintro ⟨ha,hc,hu,hX⟩
        exact ⟨⟨⟨ha,hc⟩,sub_nonneg.mpr hu⟩,hX⟩
      · rintro ⟨⟨⟨ha,hc⟩,hu⟩,hX⟩
        exact ⟨ha,hc,sub_nonneg.mp hu,hX⟩
    rw [he]
    exact (((convex_Icc a c).linear_preimage f).inter
      ((convex_Ici 0).linear_preimage gap)).inter ((convex_Iic X).linear_preimage g)
  have hconvS : Convex ℝ S := hconvD.inter ((convex_Ici (δ/2)).linear_preimage gap)
  let O := Prod.fst ⁻¹' Ioo a c ∩
    (fun p : ℝ × ℝ => p.2-p.1) ⁻¹' Ioi (δ/2) ∩ Prod.snd ⁻¹' Iio X
  have hO : IsOpen O :=
    ((isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioi.preimage (continuous_snd.sub continuous_fst))).inter
      (isOpen_Iio.preimage continuous_snd)
  have hOS : O ⊆ S := by
    intro p hp
    change ((a < p.1 ∧ p.1 < c) ∧ δ/2 < p.2-p.1) ∧ p.2 < X at hp
    change (a ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ X) ∧ δ/2 ≤ p.2-p.1
    exact ⟨⟨hp.1.1.1.le,hp.1.1.2.le,by linarith [hp.1.2],hp.2.le⟩,hp.1.2.le⟩
  let t := min (c-a) (X-a-δ/2)/4
  have ht : 0 < t := div_pos (lt_min (sub_pos.mpr hac) (by linarith)) (by norm_num)
  have ht₁ : 4*t ≤ c-a := by dsimp [t]; linarith [min_le_left (c-a) (X-a-δ/2)]
  have ht₂ : 4*t ≤ X-a-δ/2 := by dsimp [t]; linarith [min_le_right (c-a) (X-a-δ/2)]
  have hne : (interior S).Nonempty := by
    refine ⟨(a+t,a+δ/2+2*t),interior_maximal hOS hO ?_⟩
    change ((a < a+t ∧ a+t < c) ∧ δ/2 < a+δ/2+2*t-(a+t)) ∧ a+δ/2+2*t < X
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  have hu := uniqueDiffOn_convex hconvS hne
  have hcl : S ⊆ closure (interior S) := by
    rw [hconvS.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hres := Model2.isDoubleNullSolution_mono hs hSD hu
  have htransfer {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
      (w : List Bool) (hw : w.length ≤ 3) :
      EqOn (wordPartial S w f) (wordPartial D w f) S :=
    GtCore148.gt22_words_subset hSD hu hs.2.1 w (hf.of_le (by exact_mod_cast hw))
  have hrestrict {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
      (hb : JetDist 2 D f (fun _ => 0) C) : JetDist 2 S f (fun _ => 0) C := by
    apply GtCore148.gt22_jetDist_of_words
    intro w hw p hp
    rw [htransfer hf w (hw.trans (by decide)) hp]
    exact GtCore148.gt22_words_of_jetDist w hb hw p (hSD hp)
  have hr₃ : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ₃ := hs.2.2.2.2.1
  obtain ⟨_,hr3,hforce⟩ := hB S Ω r φ hres hcl (fun p hp => (hlower p hp.1).2)
    (fun p hp => (mul_le_mul_of_nonneg_left hp.2 hrpos.le).trans (hlower p hp.1).1)
    (hrestrict hs.2.2.1 hΩ) (hrestrict hr₃ hr) (hrestrict hφ₃ hφ)
  intro p hp hpδ
  have hpS : p ∈ S := ⟨hp,hpδ⟩
  have hUUU := GtCore148.gt22_words_of_jetDist [true,true,true] hr3 (by decide) p hpS
  have hUVV := GtCore148.gt22_words_of_jetDist [true,false,false] hr3 (by decide) p hpS
  rw [htransfer hr₃ [true,true,true] (by decide) hpS] at hUUU
  rw [htransfer hr₃ [true,false,false] (by decide) hpS] at hUVV
  have hmix := GtCore148.gt22_words_of_jetDist [false] hforce (by decide) p hpS
  have hcomm := wordPartial_eq_canonical hu hcl [false,true,false] hres.2.2.2.2.1
    (by simp) hpS
  have hφUVV : |wordPartial S [true,false,false] φ p| ≤ B := by
    change |partialV S (partialU S (partialV S φ)) p| ≤ B at hmix
    have he : partialV S (partialU S (partialV S φ)) p =
        wordPartial S [true,false,false] φ p := by
      simpa [wordPartial,Function.iterate_succ_apply] using hcomm
    rwa [← he]
  rw [htransfer hφ₃ [true,false,false] (by decide) hpS] at hφUVV
  exact ⟨hUUU,hUVV,hφUVV⟩

end CriticalCollapse.BnChainD
