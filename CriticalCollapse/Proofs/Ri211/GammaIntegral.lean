module

public import CriticalCollapse.Proofs.Ri211.GammaAlgebra
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull GarfExact

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1136–1138):
integrating the complete pointwise difference estimate from the normalized
centre. The displayed four terms retain the exact source quantities. -/
theorem improveA2_integral {D : Set (ℝ × ℝ)} {Λ c u v : ℝ} (huv : u ≤ v)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hv : ∀ p ∈ D, 1/4 ≤ partialV D r p)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hru : ∀ t ∈ Icc u v, r (u,t) ≤ 4*|u|) :
    |Real.log (Model2.renormLapse D Ω r (u,v))-Real.log (gamma c (u,v))| ≤
      32 * ∫ t in u..v,
        (radius (u,t)*(partialV D0 (phi c) (u,t))^2*|partialV D r (u,t)-1/2|+
        (partialV D0 (phi c) (u,t))^2*|r (u,t)-radius (u,t)|+
        |u| *|partialV D φ (u,t)-partialV D0 (phi c) (u,t)|^2+
        |u| *|partialV D0 (phi c) (u,t)| *|partialV D φ (u,t)-partialV D0 (phi c) (u,t)|) := by
  let F := fun q => Real.log (Model2.renormLapse D Ω r q)-Real.log (gamma c q)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hφv : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV hs.2.2.2.2.1 hs.2.1
  have hneq : ∀ q ∈ D, partialV D r q ≠ 0 := fun q hq => by linarith only [hv q hq]
  have hγ : ContDiffOn ℝ 1 (Model2.renormLapse D Ω r) D :=
    (hs.2.2.1.of_le (by norm_num)).div hrv hneq
  have hγ0 : ∀ q ∈ D, Model2.renormLapse D Ω r q ≠ 0 :=
    fun q hq => div_ne_zero (hs.2.2.2.2.2.1 q hq).ne' (hneq q hq)
  have hG : ContDiffOn ℝ 1 (gamma c) D0 := contDiffOn_const.mul
    ((garfExact_solution c 2 (by norm_num)).2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 (lapse c) D0)
  have hG0 : ∀ q ∈ D0, gamma c q ≠ 0 := fun q hq =>
    mul_ne_zero (by norm_num) ((garfExact_solution c 2 (by norm_num)).2.2.2.2.2.1 q hq).ne'
  have hF : ContDiffOn ℝ 1 F D := (hγ.log hγ0).sub ((hG.log hG0).mono hD0)
  have hi := Energy2.integral_partialV_segment (a := u) (b := v) (u := u) hs.2.1 hF
    (by simpa only [uIcc_of_le huv] using hseg)
  have huc := hdata.2 (u,u) (hseg u ⟨le_rfl,huv⟩) rfl
  have hGu := (GarfProv.explicit_center c).2 (u,u) (hD0 (hseg u ⟨le_rfl,huv⟩)) rfl
  have hF0 : F (u,u) = 0 := by
    dsimp [F,Model2.renormLapse,gamma]
    rw [huc.1,huc.2.2.2.2.1,hGu.2.2.2.2.1]
    norm_num
  rw [hF0,sub_zero] at hi
  have hm : MapsTo (fun t : ℝ => (u,t)) (Icc u v) D := hseg
  have hmap : ContinuousOn (fun t : ℝ => (u,t)) (Icc u v) := by fun_prop
  have hgvc : ContinuousOn (fun t => partialV D0 (phi c) (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) ((garfExact_smooth c).2.of_le (by norm_num))
      (garfExact_solution c 2 (by norm_num)).2.1).continuousOn).comp hmap (fun t ht => hD0 (hseg t ht))
  have hrc := hr2.continuousOn.comp hmap hm
  have hpvc := hrv.continuousOn.comp hmap hm
  have hfvc := hφv.continuousOn.comp hmap hm
  simp only [Function.comp_def] at hrc hpvc hfvc
  have hRc : ContinuousOn (fun t : ℝ => radius (u,t)) (Icc u v) := by unfold radius; fun_prop
  have hec : ContinuousOn (fun t =>
      radius (u,t)*(partialV D0 (phi c) (u,t))^2*|partialV D r (u,t)-1/2|+
      (partialV D0 (phi c) (u,t))^2*|r (u,t)-radius (u,t)|+
      |u| *|partialV D φ (u,t)-partialV D0 (phi c) (u,t)|^2+
      |u| *|partialV D0 (phi c) (u,t)| *|partialV D φ (u,t)-partialV D0 (phi c) (u,t)|) (Icc u v) := by
    exact ((((hRc.mul (hgvc.pow 2)).mul ((hpvc.sub continuousOn_const).abs)).add
      ((hgvc.pow 2).mul (hrc.sub hRc).abs)).add
      (continuousOn_const.mul ((hfvc.sub hgvc).abs.pow 2))).add
      ((continuousOn_const.mul hgvc.abs).mul (hfvc.sub hgvc).abs)
  have hdc := (contDiffOn_partialV (n := 0) hF hs.2.1).continuousOn.comp hmap hm
  have hle := intervalIntegral.integral_mono_on huv
    (hdc.abs.intervalIntegrable_of_Icc huv)
    ((continuousOn_const.mul hec).intervalIntegrable_of_Icc (μ := volume) huv)
    (fun t ht => improveA2_derivative_bound hs hD0 hv (hseg t ht)
      (hdata.1 _ (hseg t ht)).1 (hru t ht))
  simp only [Pi.mul_apply,Function.comp_def] at hle
  rw [intervalIntegral.integral_const_mul] at hle
  have hAbs : |F (u,v)| ≤ ∫ t in u..v, |partialV D F (u,t)| := by
    rw [← hi]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  exact hAbs.trans hle

end CriticalCollapse.Ri211
