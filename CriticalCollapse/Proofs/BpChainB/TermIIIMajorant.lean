module

public import CriticalCollapse.Proofs.BpChainB.TermIIIIntegration
public import CriticalCollapse.Proofs.BpChainB.TermIIIPowers

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory BigOperators

/-- BP-PERT-b#terms,: squaring the
four-term a6 majorant and integrating preserves the exact L² factor. -/
theorem termIII_four_component_majorant {u0 u L : ℝ} {b H : ℝ → ℝ}
    {T : Fin 4 → ℝ → ℝ} {J : Fin 4 → ℝ}
    (hu : u ∈ Ico u0 0) (hb : ContinuousOn b (Icc u0 u))
    (hH : ContinuousOn H (Icc u0 u))
    (hT : ∀ i, ContinuousOn (T i) (Icc u0 u))
    (hsum : ∀ t ∈ Icc u0 u, Real.exp (-b t)*|H t| ≤ ∑ i, T i t)
    (hJ : ∀ i, (∫ t in u0..u, |t|⁻¹*(T i t)^2) ≤ J i) :
    (∫ t in u0..u, (L^2/4)*|t|⁻¹*Real.exp (-2*b t)*(H t)^2) ≤ L^2*∑ i, J i := by
  have hiC : ContinuousOn (fun t : ℝ => |t|⁻¹) (Icc u0 u) :=
    continuousOn_id.abs.inv₀ (fun t ht => (abs_pos.mpr (ht.2.trans_lt hu.2).ne).ne')
  have hLeftC' : ContinuousOn (fun t => (L^2/4)*|t|⁻¹*Real.exp (-2*b t)*(H t)^2) (Icc u0 u) :=
    ((hiC.const_mul _).mul (hb.const_mul (-2)).rexp).mul (hH.pow 2)
  have hTC : ∀ i, ContinuousOn (fun t => |t|⁻¹*(T i t)^2) (Icc u0 u) :=
    fun i => hiC.mul ((hT i).pow 2)
  have hSC : ContinuousOn (fun t => L^2*∑ i, |t|⁻¹*(T i t)^2) (Icc u0 u) :=
    (continuousOn_finsetSum Finset.univ (fun i hi => hTC i)).const_mul _
  have hp : ∀ t ∈ Icc u0 u,
      (L^2/4)*|t|⁻¹*Real.exp (-2*b t)*(H t)^2 ≤ L^2*∑ i, |t|⁻¹*(T i t)^2 := by
    intro t ht
    have hsq := pow_le_pow_left₀ (show 0 ≤ Real.exp (-b t)*|H t| by positivity) (hsum t ht) 2
    have hsumSq : (∑ i, T i t)^2 ≤ 4*∑ i, (T i t)^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => T i t))
    have he : Real.exp (-b t)^2 = Real.exp (-2*b t) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [mul_pow,sq_abs,he] at hsq
    have hh := mul_le_mul_of_nonneg_left (hsq.trans hsumSq)
      (show 0 ≤ (L^2/4)*|t|⁻¹ by positivity)
    rw [← Finset.mul_sum]
    nlinarith only [hh]
  have hi := intervalIntegral.integral_mono_on hu.1
    (hLeftC'.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (hSC.intervalIntegrable_of_Icc (μ := volume) hu.1) hp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun i hi => (hTC i).intervalIntegrable_of_Icc (μ := volume) hu.1)] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => hJ i)) (sq_nonneg L))

/-- BP-PERT-b#terms,: the actual Term III
integral is controlled by the four uniform incoming majorants and BG3/F4.
This is an analytic integration helper; its Ji inputs are still to be derived
from the full predecessor conclusions in the graph-node wrapper. -/
theorem termIII_integrated_components {u0 u v L s : ℝ}
    {b gamma : ℝ → ℝ} {H theta : ℝ × ℝ → ℝ}
    {T : Fin 4 → ℝ × ℝ → ℝ} {J : Fin 4 → ℝ}
    (hu : u ∈ Ico u0 0) (hv : 0 ≤ v) (hL : 0 < L)
    (hH : ContinuousOn H (Icc u0 u ×ˢ Icc 0 v))
    (ht : ContinuousOn theta (Icc u0 u ×ˢ Icc 0 v))
    (hT : ∀ i, ContinuousOn (T i) (Icc u0 u ×ˢ Icc 0 v))
    (hb : ContinuousOn b (Icc u0 u)) (hg : ContinuousOn gamma (Icc u0 u))
    (hsum : ∀ q ∈ Icc u0 u ×ˢ Icc 0 v, Real.exp (-b q.1)*|H q| ≤ ∑ i, T i q)
    (hJ : ∀ z ∈ Icc 0 v, ∀ i, (∫ t in u0..u, |t|⁻¹*(T i (t,z))^2) ≤ J i)
    (henergy : ∀ t ∈ Icc u0 u,
      (∫ z in (0 : ℝ)..v, theta (t,z)^2) ≤ 40000*L*v*|t| *gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*s) :
    (∫ z in (0 : ℝ)..v,
      (∫ t in u0..u, (L/2)*|H (t,z)| *|theta (t,z)| *Real.exp (-b t))^2) ≤
      640000*L^2*v*s*∑ i, J i := by
  have hJi : ∀ i, 0 ≤ J i := by
    intro i
    exact (intervalIntegral.integral_nonneg hu.1 (fun t ht => by positivity)).trans
      (hJ 0 ⟨le_rfl,hv⟩ i)
  have hB : 0 ≤ L^2*∑ i, J i := mul_nonneg (sq_nonneg L) (Finset.sum_nonneg (fun i hi => hJi i))
  have hM := termIII_energy_majorant (B := L^2*∑ i, J i) hu hv hL.le hH ht hb (fun z hz => ?_)
  · have hE := termIII_background_energy hu.1 hv hL hg ht henergy hF4
    have hh := hM.trans (mul_le_mul_of_nonneg_left hE hB)
    convert hh using 1 <;> ring
  · exact termIII_four_component_majorant hu hb
      (hH.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩))
      (fun i => (hT i).comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩))
      (fun t ht => hsum (t,z) ⟨ht,hz⟩) (hJ z hz)

end CriticalCollapse.BpChainB
