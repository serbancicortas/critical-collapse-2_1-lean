module

public import CriticalCollapse.Proofs.B0ChainA.H1
public import CriticalCollapse.Proofs.SmallB151.RegionIIInst
public import CriticalCollapse.Proofs.Rii283.SourceSlices

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284): a finite
prefix of the initial ray has a uniform trace bound from its L2 energy. -/
theorem h1_energy_prefix {a b M : ℝ} {ψ ψV : ℝ → ℝ}
    (hab : a < b) (hM : b-a ≤ M)
    (hψ : ContinuousOn ψ (Icc a b)) (hψV : ContinuousOn ψV (Icc a b))
    (hder : ∀ V ∈ Ioo a b, HasDerivAt ψ (ψV V) V)
    (hzero : ψ a = 0) (henergy : (∫ V in a..b, ψV V^2) ≤ 1) :
    |ψ b| ≤ (1+M)/2 := by
  have hi : IntervalIntegrable ψV MeasureTheory.volume a b := hψV.intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun V => ψV V^2) MeasureTheory.volume a b := (hψV.pow 2).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hψ hder hi
  rw [hzero,sub_zero] at hftc
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := ψV) hab.le
  have hib : IntervalIntegrable (fun V => (ψV V^2+1)/2) MeasureTheory.volume a b := (((hψV.pow 2).add continuousOn_const).div_const 2).intervalIntegrable_of_Icc hab.le
  have hle : (∫ V in a..b, |ψV V|) ≤ ∫ V in a..b, (ψV V^2+1)/2 := by
    apply intervalIntegral.integral_mono_on hab.le hi.abs hib
    intro V hV
    nlinarith [sq_nonneg (|ψV V|-1),sq_abs (ψV V)]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add hi2 intervalIntegrable_const,
    intervalIntegral.integral_const] at hle
  simp only [smul_eq_mul,mul_one] at hle
  rw [Real.norm_eq_abs,hftc] at hn
  simp only [Real.norm_eq_abs] at hn
  linarith

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.140,L.284): the
ENTIRE two-integral A1 expression controls the scalar error on every finite
prefix of the actual initial ray. Its bulk term is proved nonnegative on the
actual curved carrier. No derivative extension at V=0 is assumed. -/
theorem h1_initial_ray_energy {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hU : |uIn| ≤ 1)
    {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (regionIIV n (b0c n) Λ uIn))
    (hzero : ψ (uIn,coordV n (vCurve (b0c n) Λ uIn)) = 0)
    (hEnergy : ∀ V ∈ Ioo (coordV n (vCurve (b0c n) Λ uIn)) 0,
      let E := regionIIRect n (b0c n) Λ uIn uIn V
      let ψV := partialV E ψ
      (∫ W in coordV n (vCurve (b0c n) Λ uIn)..V, ψV (uIn,W)^2) +
      (∫ u in uIn..uCurve (b0c n) Λ (-|V|^(2*n)),
        ∫ W in coordV n (vCurve (b0c n) Λ u)..V,
          |u|⁻¹*ψV (u,W)^2) ≤ |uIn|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) :
    ∀ V ∈ Ioo (coordV n (vCurve (b0c n) Λ uIn)) 0,
      |ψ (uIn,V)| ≤ (1 - coordV n (vCurve (b0c n) Λ uIn))/2 := by
  intro V hV
  let c := b0c n
  let a := coordV n (vCurve c Λ uIn)
  let b := uCurve c Λ (-|V|^(2*n))
  let E := regionIIRect n c Λ uIn uIn V
  have hp : (uIn,V) ∈ regionIIV n c Λ uIn :=
    (SmallB151.regionIIV_iff (by omega) c Λ uIn (uIn,V)).2 ⟨le_rfl,huIn,hV.1.le,hV.2⟩
  obtain ⟨hE,_,_,_,hseg⟩ := SmallB151.regionIIRect_geometry hn (b0c_sq_eq n hn) hΛ hp hV.1
  have hsub : E ⊆ regionIIV n c Λ uIn := fun _ h => h.1
  have hψE : ContDiffOn ℝ 1 ψ E := hψ.mono hsub
  have hmap : MapsTo (fun W => (uIn,W)) (Icc a V) E := by
    intro W hW
    exact hseg uIn left_mem_uIcc W (by simpa only [uIcc_of_le hV.1.le] using hW)
  have huB : uIn ≤ b := (hmap ⟨hV.1.le,le_rfl⟩).2.2.1
  have hbulk : 0 ≤ ∫ u in uIn..b, ∫ W in coordV n (vCurve c Λ u)..V,
      |u|⁻¹*(partialV E ψ (u,W))^2 := by
    apply intervalIntegral.integral_nonneg huB
    intro u hu
    have hm := hseg u (by change u ∈ uIcc uIn b; rwa [uIcc_of_le huB]) V right_mem_uIcc
    apply intervalIntegral.integral_nonneg_of_forall hm.2.2.2.1
    intro W
    positivity
  have henergy := hEnergy V hV
  have hδ : 0 ≤ 2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2) := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 ≤ (4*(n : ℝ)-1)/(8*(n : ℝ)^2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hbound := Real.rpow_le_one (abs_nonneg uIn) hU hδ
  have hprefix : (∫ W in a..V, (partialV E ψ (uIn,W))^2) ≤ 1 := by
    dsimp only [a,b,E,c] at hbulk ⊢
    linarith
  have hcψ := hψE.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hcV := (Calc.contDiffOn_partialV hE hψE).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hmap
  apply h1_energy_prefix hV.1 (by linarith [hV.2]) hcψ hcV
  · intro W hW
    exact (Rii283.vertical_slice_hasDerivWithinAt (hψE.differentiableOn one_ne_zero)
      hmap ⟨hW.1.le,hW.2.le⟩).hasDerivAt (Icc_mem_nhds hW.1 hW.2)
  · exact hzero
  · exact hprefix

end CriticalCollapse.B0ChainA
