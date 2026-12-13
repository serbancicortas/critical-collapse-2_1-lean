module

public import CriticalCollapse.Proofs.B03265.CornerJetProfile
public import CriticalCollapse.Proofs.B03265.CornerRectGeometry
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section
namespace CriticalCollapse.B03265
open Set Ode4 Bnc04b

/-- Graph node BNC09-03, actual continuity closure. An improving estimate for the actual restricted solution
removes the pointwise bootstrap on every aspect ratio. The improvement
is an explicit premise of this intermediate continuity lemma. -/
theorem bnc0903_actual_profile_close {c x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hK : 0 < K) {r ω φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (cornerNullRectangle c x y))
    (hω : ContDiffOn ℝ 2 ω (cornerNullRectangle c x y))
    (hφ : ContDiffOn ℝ 2 φ (cornerNullRectangle c x y))
    (h0 : cornerJetProfile (cornerNullRectangle c x y) r ω φ (c,c) ≤ K)
    (himprove : ∀ t ∈ Ioc (0:ℝ) 1,
      (∀ p ∈ cornerNullRectangle c (t*x) (t*y),
        cornerJetProfile (cornerNullRectangle c (t*x) (t*y)) r ω φ p ≤ 4*K) →
      Inv.fieldCkNorm 2 (cornerNullRectangle c (t*x) (t*y)) φ+
        Inv.fieldCkNorm 2 (cornerNullRectangle c (t*x) (t*y)) ω+
        Inv.fieldCkNorm 3 (cornerNullRectangle c (t*x) (t*y)) r ≤ K) :
    (∀ p ∈ cornerNullRectangle c x y,
      cornerJetProfile (cornerNullRectangle c x y) r ω φ p < 2*K) ∧
    Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) ω+
      Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ K := by
  let D := cornerNullRectangle c x y
  let chart := fun z : ℝ × ℝ => (c-z.1,c+z.2)
  let g := cornerJetProfile D r ω φ ∘ chart
  have hcal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :=
    bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-a,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
      ⟨c,⟨le_rfl,by linarith⟩,c+b,⟨by linarith,le_rfl⟩,by linarith⟩
  have hD : UniqueDiffOn ℝ D := (hcal hx hy).1
  have hcl : D ⊆ closure (interior D) := (hcal hx hy).2
  have hc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hchart : MapsTo chart (cornerRectangle x y) D := by
    intro z hz
    change (c-x ≤ c-z.1 ∧ c-z.1 ≤ c) ∧ (c ≤ c+z.2 ∧ c+z.2 ≤ c+y)
    exact ⟨⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩,
      ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have hg : ContinuousOn g (cornerRectangle x y) :=
    (bnc0903_profile_continuous hD hr hω hφ).comp
      ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.add continuous_snd)).continuousOn hchart
  have hsub {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : cornerNullRectangle c (t*x) (t*y) ⊆ D := by
    intro p hp
    have htx := mul_le_of_le_one_left hx.le ht.2
    have hty := mul_le_of_le_one_left hy.le ht.2
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hrestrict {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :=
    bnc0903_profile_restrict (hsub ⟨ht.1.le,ht.2⟩)
      (hcal (mul_pos ht.1 hx) (mul_pos ht.1 hy)).1 hD hr hω hφ
  have hpoint {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) {p : ℝ × ℝ}
      (hp : p ∈ cornerNullRectangle c (t*x) (t*y)) :
      cornerJetProfile D r ω φ p ≤ cornerEnvelope x y g t := by
    let z : ℝ × ℝ := ((c-p.1)/t,(p.2-c)/t)
    have hz : z ∈ cornerRectangle x y := by
      refine ⟨⟨div_nonneg (by linarith [hp.1.2]) ht.1.le,?_⟩,
        ⟨div_nonneg (by linarith [hp.2.1]) ht.1.le,?_⟩⟩
      · apply (div_le_iff₀ ht.1).mpr
        nlinarith only [hp.1.1]
      · apply (div_le_iff₀ ht.1).mpr
        nlinarith only [hp.2.2]
    have he : chart (t*z.1,t*z.2)=p := by
      dsimp only [chart,z]
      ext <;> field_simp [ne_of_gt ht.1] <;> ring
    have hh := bnc0903_le_envelope hg ⟨ht.1.le,ht.2⟩ hz
    change cornerJetProfile D r ω φ (chart (t*z.1,t*z.2)) ≤ _ at hh
    rwa [he] at hh
  have hstart : cornerEnvelope x y g 0 ≤ K := by
    rw [bnc0903_envelope_zero hx.le hy.le]
    simpa only [g,Function.comp_apply,chart,sub_zero,add_zero] using h0
  have hstep (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (hboot : cornerEnvelope x y g t ≤ 4*K) : cornerEnvelope x y g t ≤ K+0 := by
    by_cases ht0 : t=0
    · simpa only [ht0,add_zero] using hstart
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩
    have hi := himprove t ht' (fun p hp => by rw [hrestrict ht' hp]; exact (hpoint ht' hp).trans hboot)
    have htcal := hcal (mul_pos ht'.1 hx) (mul_pos ht'.1 hy)
    have hnorm (p : ℝ × ℝ) (hp : p ∈ cornerNullRectangle c (t*x) (t*y)) :
        cornerJetProfile D r ω φ p ≤ K := by
      rw [← hrestrict ht' hp]
      exact (bnc0903_profile_le_norms (isCompact_Icc.prod isCompact_Icc) htcal.1 htcal.2
        (hr.mono (hsub ht)) (hω.mono (hsub ht)) (hφ.mono (hsub ht)) hp).trans hi
    apply csSup_le
    · exact ⟨g (t*0,t*0),⟨(0,0),⟨⟨le_rfl,hx.le⟩,⟨le_rfl,hy.le⟩⟩,rfl⟩⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hm : chart (t*z.1,t*z.2) ∈ cornerNullRectangle c (t*x) (t*y) := by
        have hx1 := mul_le_mul_of_nonneg_left hz.1.2 ht.1
        have hy1 := mul_le_mul_of_nonneg_left hz.2.2 ht.1
        have hx0 := mul_nonneg ht.1 hz.1.1
        have hy0 := mul_nonneg ht.1 hz.2.1
        change (c-t*x ≤ c-t*z.1 ∧ c-t*z.1 ≤ c) ∧
          (c ≤ c+t*z.2 ∧ c+t*z.2 ≤ c+t*y)
        constructor <;> constructor <;> linarith only [hx1,hy1,hx0,hy0]
      exact (hnorm _ hm).trans (by simp)
  have hclose := bnc0903_continuity_close (bnc0903_envelope_continuous hg) hK hstart hK hstep
  have hfinal (p : ℝ × ℝ) (hp : p ∈ D) : cornerJetProfile D r ω φ p < 2*K := by
    exact (hpoint (t := 1) ⟨by norm_num,le_rfl⟩ (by simpa only [one_mul] using hp)).trans_lt
      (hclose 1 ⟨by norm_num,le_rfl⟩)
  refine ⟨hfinal,?_⟩
  simpa only [one_mul] using himprove 1 ⟨by norm_num,le_rfl⟩ (fun p hp => by
    have hh := hfinal p (by simpa only [one_mul] using hp)
    simpa only [one_mul] using (show cornerJetProfile D r ω φ p ≤ 4*K by linarith only [hh,hK]))

end CriticalCollapse.B03265
