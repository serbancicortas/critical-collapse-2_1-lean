module

public import CriticalCollapse.Proofs.Bnc181.CentreRect
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt DoubleNull

/-- Graph node BNC-08#steps-1-3, centre initial values
: the first
log-lapse jets vanish at the centre, and the second pure-u jet is
phi_u squared minus Lambda/2. Ray u and the centre trace derive
these values; no lapse jet at the centre is an added premise. -/
theorem bnc08_centre_lapse_values {Λ a b : ℝ} (hab : a < b)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle a b) Ω r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle a b) r)
    (hΩ : ∀ t ∈ Icc a b, Ω (t,t)=1) :
    ∀ t ∈ Icc a b,
      partialU (centreTriangle a b) (fun p => Real.log (Ω p)) (t,t)=0 ∧
      partialV (centreTriangle a b) (fun p => Real.log (Ω p)) (t,t)=0 ∧
      partialU (centreTriangle a b)
          (partialU (centreTriangle a b) (fun p => Real.log (Ω p))) (t,t)=
        (partialU (centreTriangle a b) φ (t,t))^2-Λ/2 := by
  let D := centreTriangle a b
  let ω := fun p => Real.log (Ω p)
  have hw : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hdiag : ∀ t, (t,t) ∈ D →
      UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t := by
    intro t ht
    change UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ centreTriangle a b} t
    rw [Bnc181.centreTriangle_diag]
    exact uniqueDiffOn_Icc hab t ⟨ht.1,ht.2.2⟩
  have hz : ∀ t, (t,t) ∈ D → r (t,t)=0 := by
    intro t ht
    have hm : (t,t) ∈ D ∩ centerLine := ⟨ht,rfl⟩
    rw [← hnorm.1] at hm
    exact hm.2
  have hu : ∀ t, (t,t) ∈ D → partialU D r (t,t)= -(1/2 : ℝ) := by
    intro t ht
    have he := CentreExt.partialU_eq_neg_half_of_centre
      (hs.2.2.2.1.differentiableOn (by norm_num) _ ht) hz ht (hdiag t ht) (hnorm.2 t ht)
    linarith
  have hwu : ∀ t, (t,t) ∈ D → partialU D ω (t,t)=0 := by
    intro t ht
    have hruu := (Ode3.bnc0902_regular_centre_radius_second_jets
      (by norm_num : 3 ≤ 3) hs hnorm hdiag
      (mem_closure_interior_centreTriangle hab ht) ht).1
    have he := (GtMisc.gt22_pureRadius_equations hs ht).1
    rw [hruu,hu t ht,hz t ht] at he
    change 0 = partialU D ω (t,t)*(-(1/2 : ℝ))-0*(partialU D φ (t,t))^2 at he
    linarith
  intro t ht
  have hp : (t,t) ∈ D := ⟨ht.1,le_rfl,ht.2⟩
  have hωd := hw.differentiableOn (by norm_num) _ hp
  have hωtrace : ∀ s, (s,s) ∈ D → ω (s,s)=0 := by
    intro s hs'
    dsimp [ω]
    rw [hΩ s ⟨hs'.1,hs'.2.2⟩,Real.log_one]
  have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    hωd hωtrace (hdiag t hp) (hs.2.1 _ hp) hp
  have hwv : partialV D ω (t,t)=0 := by linarith [hwu t hp]
  have hdwu := (contDiffOn_partialU (n := 2) hw hs.2.1).differentiableOn
    (by norm_num) _ hp
  have hsum2 := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    hdwu hwu (hdiag t hp) (hs.2.1 _ hp) hp
  have hcomm := DoubleNull.partialU_partialV_comm (hw.of_le (by norm_num)) hs.2.1 hp
    (mem_closure_interior_centreTriangle hab hp)
  have hscalar := (hs.2.2.2.2.2.2 _ hp).1
  rw [hz t hp,hu t hp,hnorm.2 t hp] at hscalar
  have hpuv : partialU D φ (t,t)=partialV D φ (t,t) := by linarith
  have hlapse := (hs.2.2.2.2.2.2 _ hp).2.2.1
  rw [hΩ t ht] at hlapse
  change 2*partialU D (partialV D ω) (t,t)=
    -2*partialU D φ (t,t)*partialV D φ (t,t)+Λ*1 at hlapse
  refine ⟨hwu t hp,hwv,?_⟩
  change partialU D (partialU D ω) (t,t)=(partialU D φ (t,t))^2-Λ/2
  rw [hpuv] at hlapse ⊢
  nlinarith

/-- Graph node BNC-08#steps-1-3, datum form of the second
centre lapse value: the source a'(t)
is a within-interval derivative, so the endpoint formula uses no
extension of the centre datum outside its closed interval. -/
theorem bnc08_centre_lapse_datum {Λ a b t da : ℝ} (hab : a < b)
    {Ω r φ : ℝ × ℝ → ℝ} {datum : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle a b) Ω r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle a b) r)
    (hΩ : ∀ s ∈ Icc a b, Ω (s,s)=1)
    (htrace : ∀ s ∈ Icc a b, φ (s,s)=datum s)
    (ht : t ∈ Icc a b) (hd : HasDerivWithinAt datum da (Icc a b) t) :
    partialU (centreTriangle a b)
        (partialU (centreTriangle a b) (fun p => Real.log (Ω p))) (t,t)=da^2/4-Λ/2 := by
  have hp : (t,t) ∈ centreTriangle a b := ⟨ht.1,le_rfl,ht.2⟩
  have hφd := hs.2.2.2.2.1.differentiableOn (by norm_num) _ hp
  have hmaps : MapsTo (fun s : ℝ => ((s,s) : ℝ × ℝ)) (Icc a b) (centreTriangle a b) :=
    fun s hs' => ⟨hs'.1,le_rfl,hs'.2⟩
  have hdg : HasDerivWithinAt (fun s : ℝ => ((s,s) : ℝ × ℝ)) ((1 : ℝ),1) (Icc a b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hcomp := hφd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s,s)) t hdg hmaps
  have he := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hcomp
    (hd.congr (fun s hs' => htrace s hs') (htrace t ht))
  rw [CentreExt.clm_apply_pair] at he
  simp only [one_mul] at he
  change partialU (centreTriangle a b) φ (t,t)+partialV (centreTriangle a b) φ (t,t)=da at he
  have hzero : r (t,t)=0 := by
    have hm : (t,t) ∈ centreTriangle a b ∩ centerLine := ⟨hp,rfl⟩
    rw [← hnorm.1] at hm
    exact hm.2
  have hru := CentreExt.partialU_eq_neg_half_of_centre
    (hs.2.2.2.1.differentiableOn (by norm_num) _ hp)
    (fun s hs' => by
      have hm : (s,s) ∈ centreTriangle a b ∩ centerLine := ⟨hs',rfl⟩
      rw [← hnorm.1] at hm
      exact hm.2) hp (by rw [Bnc181.centreTriangle_diag]; exact uniqueDiffOn_Icc hab t ht)
    (hnorm.2 t hp)
  have hscalar := (hs.2.2.2.2.2.2 _ hp).1
  rw [hzero,hnorm.2 t hp,hru] at hscalar
  have hpu : partialU (centreTriangle a b) φ (t,t)=da/2 := by linarith
  rw [(bnc08_centre_lapse_values hab hs hnorm hΩ t ht).2.2,hpu]
  ring

end CriticalCollapse.BnChainC
