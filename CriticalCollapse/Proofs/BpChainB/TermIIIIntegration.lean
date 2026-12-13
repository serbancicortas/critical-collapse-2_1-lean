module

public import CriticalCollapse.Proofs.BpChainB.TermIAnalysis
public import CriticalCollapse.Proofs.BpChainB.ThetaEnergy
public import CriticalCollapse.Proofs.Ext244.EnergyCalculus

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: weighted incoming
Cauchy-Schwarz followed by outgoing integration and Fubini. The factor B is
a uniform incoming squared majorant; the energy factor remains the actual
source theta integral. This analytic helper imposes no positive-height cutoff. -/
theorem termIII_energy_majorant {u0 u v L B : ℝ}
    {b : ℝ → ℝ} {H theta : ℝ × ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (hH : ContinuousOn H (Icc u0 u ×ˢ Icc 0 v))
    (ht : ContinuousOn theta (Icc u0 u ×ˢ Icc 0 v))
    (hb : ContinuousOn b (Icc u0 u))
    (hmajor : ∀ z ∈ Icc 0 v,
      (∫ t in u0..u, (L^2/4)*|t|⁻¹*Real.exp (-2*b t)*H (t,z)^2) ≤ B) :
    (∫ z in (0 : ℝ)..v,
      (∫ t in u0..u, (L/2)*|H (t,z)| *|theta (t,z)| *Real.exp (-b t))^2) ≤
      B*(∫ t in u0..u, |t| *(∫ z in (0 : ℝ)..v, theta (t,z)^2)) := by
  let R := Icc u0 u ×ˢ Icc 0 v
  have hneg : ∀ t ∈ Icc u0 u, t < 0 := fun t ht => ht.2.trans_lt hu.2
  have hroot : ContinuousOn (fun t : ℝ => Real.sqrt |t|) (Icc u0 u) :=
    continuousOn_id.abs.sqrt
  have hrootPos : ∀ t ∈ Icc u0 u, 0 < Real.sqrt |t| :=
    fun t ht => Real.sqrt_pos.2 (abs_pos.mpr (hneg t ht).ne)
  have hhc : ContinuousOn (fun q : ℝ × ℝ =>
      (L/2)*|H q| *|theta q| *Real.exp (-b q.1)) R :=
    (((hH.abs.const_mul _).mul ht.abs).mul
      (hb.comp continuous_fst.continuousOn (fun q hq => hq.1)).neg.rexp)
  have hec : ContinuousOn (fun q : ℝ × ℝ => |q.1| *theta q^2) R :=
    continuous_fst.continuousOn.abs.mul (ht.pow 2)
  have hhcJ := incoming_integral_continuous hu.1 hhc
  have hecJ := incoming_integral_continuous hu.1 hec
  have hpoint : ∀ z ∈ Icc 0 v,
      (∫ t in u0..u, (L/2)*|H (t,z)| *|theta (t,z)| *Real.exp (-b t))^2 ≤
      B*(∫ t in u0..u, |t| *theta (t,z)^2) := by
    intro z hz
    have hm : MapsTo (fun t : ℝ => (t,z)) (Icc u0 u) R := fun t ht => ⟨ht,hz⟩
    have hth := ht.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hHH := hH.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hfc : ContinuousOn (fun t => Real.sqrt |t| *theta (t,z)) (Icc u0 u) := hroot.mul hth
    have hgc : ContinuousOn (fun t => (L/2)*(Real.sqrt |t|)⁻¹*H (t,z)*Real.exp (-b t)) (Icc u0 u) :=
      (((hroot.inv₀ (fun t ht => (hrootPos t ht).ne')).const_mul _).mul hHH).mul hb.neg.rexp
    have hCS := interval_cross_energy hu.1 hfc hgc
    have hprod : (∫ t in u0..u,
        |Real.sqrt |t| *theta (t,z)| *|(L/2)*(Real.sqrt |t|)⁻¹*H (t,z)*Real.exp (-b t)|) =
        (∫ t in u0..u, (L/2)*|H (t,z)| *|theta (t,z)| *Real.exp (-b t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc u0 u := by simpa only [uIcc_of_le hu.1] using ht
      dsimp only
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ L/2), abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
      field_simp [(hrootPos t ht').ne']
    have hf2 : (∫ t in u0..u, (Real.sqrt |t| *theta (t,z))^2) =
        (∫ t in u0..u, |t| *theta (t,z)^2) := by
      simp_rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
    have hg2 : (∫ t in u0..u, ((L/2)*(Real.sqrt |t|)⁻¹*H (t,z)*Real.exp (-b t))^2) =
        (∫ t in u0..u, (L^2/4)*|t|⁻¹*Real.exp (-2*b t)*H (t,z)^2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have he : Real.exp (-b t)^2 = Real.exp (-2*b t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      simp only [mul_pow, div_pow, inv_pow, Real.sq_sqrt (abs_nonneg _),he]
      ring
    rw [hprod,hf2,hg2] at hCS
    have hn : 0 ≤ ∫ t in u0..u, |t| *theta (t,z)^2 :=
      intervalIntegral.integral_nonneg hu.1 (fun t ht => by positivity)
    exact hCS.trans (by simpa only [mul_comm B] using
      mul_le_mul_of_nonneg_left (hmajor z hz) hn)
  have hi := intervalIntegral.integral_mono_on hv
    ((hhcJ.pow 2).intervalIntegrable_of_Icc (μ := volume) hv)
    ((hecJ.const_mul B).intervalIntegrable_of_Icc (μ := volume) hv) hpoint
  dsimp only [Pi.pow_apply,Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← Ext244.energy_integral_swap hu.1 hv hec] at hi
  have heq : (∫ t in u0..u, ∫ z in (0 : ℝ)..v, |t| *theta (t,z)^2) =
      ∫ t in u0..u, |t| *(∫ z in (0 : ℝ)..v, theta (t,z)^2) := by
    simp_rw [intervalIntegral.integral_const_mul]
  rwa [heq] at hi

/-- BP-PERT-b#terms,: the actual
background energy and source F4 give precisely 640000 v s for the first
factor of Term III. -/
theorem termIII_background_energy {u0 u v L s : ℝ}
    {gamma : ℝ → ℝ} {theta : ℝ × ℝ → ℝ}
    (hu : u0 ≤ u) (hv : 0 ≤ v) (hL : 0 < L)
    (hg : ContinuousOn gamma (Icc u0 u))
    (ht : ContinuousOn theta (Icc u0 u ×ˢ Icc 0 v))
    (henergy : ∀ t ∈ Icc u0 u,
      (∫ z in (0 : ℝ)..v, theta (t,z)^2) ≤ 40000*L*v*|t| *gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*s) :
    (∫ t in u0..u, |t| *(∫ z in (0 : ℝ)..v, theta (t,z)^2)) ≤ 640000*v*s := by
  have hec : ContinuousOn (fun t => ∫ z in (0 : ℝ)..v, theta (t,z)^2) (Icc u0 u) :=
    Ext244.energy_inner_continuous hv (ht.pow 2)
  have htc : ContinuousOn (fun t => (40000*L*v)*(t^2*gamma t)) (Icc u0 u) :=
    ((continuousOn_id.pow 2).mul hg).const_mul _
  have hi := intervalIntegral.integral_mono_on hu
    ((continuousOn_id.abs.mul hec).intervalIntegrable_of_Icc (μ := volume) hu)
    (htc.intervalIntegrable_of_Icc (μ := volume) hu) (fun t ht => ?_)
  · dsimp only [Pi.mul_apply,id_eq] at hi
    rw [intervalIntegral.integral_const_mul,hF4] at hi
    have heq : 40000*L*v*(16/L*s) = 640000*v*s := by field_simp; ring
    rwa [heq] at hi
  · have hh := mul_le_mul_of_nonneg_left (henergy t ht) (abs_nonneg t)
    calc
      _ ≤ _ := hh
      _ = _ := by
        have heq : |t| *|t| = t^2 := by rw [← pow_two,sq_abs]
        calc
          _ = (40000*L*v)*((|t| *|t|)*gamma t) := by ring
          _ = _ := by rw [heq]

end CriticalCollapse.BpChainB
