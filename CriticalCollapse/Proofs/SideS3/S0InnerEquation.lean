module

public import CriticalCollapse.Proofs.SideS3.S0RadialKernel

/-! # The actual homogeneous inner equation of GT-CT-S0
Source: L.251–262.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.251): W reads only the closed sideways past of its output. -/
lemma sideW_congr_triangle {t₀ δ ρ σ t : ℝ} {g h : ℝ × ℝ → ℝ}
    (he : EqOn g h (sideTriangle t₀ δ)) (hp : (ρ,t) ∈ sideTriangle t₀ δ)
    (hσ : σ ∈ Icc 0 ρ) : sideW g ρ σ t = sideW h ρ σ t := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith [hσ.2])] at hs
  simp only [he (sideTriangle_cone hp hσ (abs_le.2 hs))]

/-- Graph node GT-CT-S0 (L.257): the first radial formula is the actual derivative
for data continuous on the source triangle, at a time-interior point with ρ > σ. -/
lemma hasDerivAt_innerFirstRadial {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun r => sideW g r σ t) (sideWR g ρ σ t) ρ := by
  have hδ : 0 ≤ δ := by linarith
  have hp : (ρ,t) ∈ sideTriangle t₀ δ := ⟨by linarith,by linarith,htlo.le,hthi.le⟩
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hd := hasDerivAt_sideW_radial hK hσ hσρ.le t
  rw [← sideWR1_eq hσ hσρ.le K,sideWR1_congr he hp ⟨hσ.le,hσρ.le⟩,
    sideWR1_eq hσ hσρ.le g] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hσρ,
    Iio_mem_nhds (show ρ < t-t₀ by linarith),
    Iio_mem_nhds (show ρ < t₀+δ-t by linarith)] with r hr hrlo hrhi
  change σ < r at hr
  change r < t-t₀ at hrlo
  change r < t₀+δ-t at hrhi
  have hp' : (r,t) ∈ sideTriangle t₀ δ := ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact (sideW_congr_triangle he hp' ⟨hσ.le,hr.le⟩).symm

/-- Graph node GT-CT-S0 (L.253): the first time formula is the actual derivative
for data merely continuous on the source triangle. -/
lemma hasDerivAt_innerFirstTime {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun τ => sideW g ρ σ τ) (sideWT g ρ σ t) t := by
  have hδ : 0 ≤ δ := by linarith
  have hp : (ρ,t) ∈ sideTriangle t₀ δ := ⟨by linarith,by linarith,htlo.le,hthi.le⟩
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hd := hasDerivAt_sideW_time hK hσ hσρ t
  rw [sideWT_congr he hp ⟨hσ.le,hσρ⟩] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htlo hthi] with τ hτ
  have hp' : (ρ,τ) ∈ sideTriangle t₀ δ := ⟨by linarith,by linarith,hτ.1.le,hτ.2.le⟩
  exact (sideW_congr_triangle he hp' ⟨hσ.le,hσρ⟩).symm

/-- Graph node GT-CT-S0 (L.253–255): on each inner slice, a time derivative
can be moved onto the C¹ data without a global smoothness hypothesis. -/
theorem gtCtS0_innerTimeCommutation {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun τ => sideW g ρ σ τ)
      (sideW (partialV (sideTriangle t₀ δ) g) ρ σ t) t := by
  let Δ := sideTriangle t₀ δ
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hδ : 0 < δ := by linarith
  have hσδ : σ ≤ δ/2 := by linarith
  have hgc : ContinuousOn (partialV Δ g) Δ :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  let U : Set (ℝ × ℝ) := {q | (ρ,q.2) ∈ sideOpen σ} ∩
    {q | t₀+σ < q.1-q.2 ∧ q.1-q.2 < t₀+δ-σ}
  have hU : IsOpen U := ((isOpen_sideOpen hσ).preimage (by fun_prop)).inter
    ((isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).inter
      (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const))
  have hmap : ∀ q ∈ U, (σ,q.1-q.2) ∈ Δ := fun q hq => ⟨hσ.le,hσδ,hq.2.1.le,hq.2.2.le⟩
  have hcK : ContinuousOn (fun q : ℝ × ℝ => sideKExt σ (ρ,q.2)) U := by
    intro q hq
    exact ((contDiffAt_sideKExt (n := 1) hσ hq.1).continuousAt.comp
      (f := fun q : ℝ × ℝ => (ρ,q.2)) (by fun_prop)).continuousWithinAt
  have hcg : ContinuousOn (fun q : ℝ × ℝ => g (σ,q.1-q.2)) U :=
    hg.continuousOn.comp (by fun_prop) hmap
  have hcg' : ContinuousOn (fun q : ℝ × ℝ => partialV Δ g (σ,q.1-q.2)) U :=
    hgc.comp (by fun_prop) hmap
  have hd : ∀ q ∈ U, HasDerivAt (fun τ => sideKExt σ (ρ,q.2)*g (σ,τ-q.2))
      (sideKExt σ (ρ,q.2)*partialV Δ g (σ,q.1-q.2)) q.1 := by
    intro q hq
    have hp : (σ,q.1-q.2) ∈ Δ := hmap q hq
    have hs : {y | (σ,y) ∈ Δ} ∈ 𝓝 (q.1-q.2) := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hq.2.1 hq.2.2)
      intro y hy
      exact ⟨hσ.le,hσδ,hy.1.le,hy.2.le⟩
    have hgD := (hasDerivWithinAt_timeSlice
      (hg.differentiableOn (by norm_num) _ hp)).hasDerivAt hs
    simpa only [Function.comp_def,mul_one,id_eq,Δ] using!
      (hgD.comp q.1 ((hasDerivAt_id q.1).sub_const q.2)).const_mul (sideKExt σ (ρ,q.2))
  have hseg : ({t} ×ˢ uIcc (-(ρ-σ)) (ρ-σ)) ⊆ U := by
    rintro ⟨τ,s⟩ ⟨hτ,hs⟩
    simp only [mem_singleton_iff] at hτ
    subst τ
    rw [uIcc_of_le (by linarith)] at hs
    exact ⟨sideRegion_subset_open hσ ⟨hσρ,abs_le.2 hs⟩,by linarith [hs.2],by linarith [hs.1]⟩
  have hi := hasDerivAt_movingIntegral_open
    (F := fun τ s => sideKExt σ (ρ,s)*g (σ,τ-s))
    (F' := fun τ s => sideKExt σ (ρ,s)*partialV Δ g (σ,τ-s))
    hU (hcK.mul hcg) (hcK.mul hcg') hd
    (hasDerivAt_const t (-(ρ-σ))) (hasDerivAt_const t (ρ-σ)) hseg
  have he (f : ℝ × ℝ → ℝ) : (fun τ => ∫ s in -(ρ-σ)..(ρ-σ), sideKExt σ (ρ,s)*f (σ,τ-s)) =
      (fun τ => sideW f ρ σ τ) := by
    funext τ
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp only [← sideK_eq_ext hσ (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,abs_le.2 hs⟩)]
  simp only [mul_zero,add_zero,sub_zero] at hi
  rw [he g] at hi
  rw [show (∫ s in -(ρ-σ)..(ρ-σ),sideKExt σ (ρ,s)*partialV Δ g (σ,t-s)) =
    sideW (partialV Δ g) ρ σ t from congrFun (he (partialV Δ g)) t] at hi
  exact hi

/-- Graph node GT-CT-S0 (L.255): the actual second time derivative of W exists
and equals the first-time formula applied to ∂t g. -/
theorem gtCtS0_innerSecondTime {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun τ => deriv (fun y => sideW g ρ σ y) τ)
      (sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t) t := by
  have hδ : 0 < δ := by linarith
  have hgc : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  apply (hasDerivAt_innerFirstTime hgc hσ hσρ htlo hthi).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htlo hthi] with τ hτ
  exact (gtCtS0_innerTimeCommutation hg hσ hσρ hτ.1 hτ.2).deriv

/-- Graph node GT-CT-S0: W has actual second
radial and time derivatives and solves the homogeneous EPD equation for ρ > σ,
at all time-interior output points. This closes step 1 of the source proof. -/
theorem gtCtS0_innerEPD {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    deriv (fun r => deriv (fun y => sideW g y σ t) r) ρ +
      deriv (fun r => sideW g r σ t) ρ/ρ -
      deriv (fun τ => deriv (fun y => sideW g ρ σ y) τ) t = 0 := by
  have he : (fun r => deriv (fun y => sideW g y σ t) r) =ᶠ[𝓝 ρ] (fun r => sideWR g r σ t) := by
    filter_upwards [Ioi_mem_nhds hσρ,
      Iio_mem_nhds (show ρ < t-t₀ by linarith),
      Iio_mem_nhds (show ρ < t₀+δ-t by linarith)] with r hr hlo hhi
    change σ < r at hr
    change r < t-t₀ at hlo
    change r < t₀+δ-t at hhi
    exact (hasDerivAt_innerFirstRadial hg.continuousOn hσ hr (by linarith) (by linarith)).deriv
  have hrr := ((gtCtS0_innerHomogeneous hg hσ hσρ.le htlo hthi).congr_of_eventuallyEq he).deriv
  have hr := (hasDerivAt_innerFirstRadial hg.continuousOn hσ hσρ htlo hthi).deriv
  have htt := (gtCtS0_innerSecondTime hg hσ hσρ.le htlo hthi).deriv
  rw [hrr,hr,htt]
  ring

end CriticalCollapse.SideS3
