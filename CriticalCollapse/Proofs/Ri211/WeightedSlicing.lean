module

public import CriticalCollapse.Proofs.Ri211.IntegralTools
public import CriticalCollapse.Proofs.Ri211.EnergySlicing

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt LocRi191

/-- Graph node RIA-ES: a squared-kernel bound and
a scalar L2 flux bound give the exact sliced Schwarz majorant. -/
theorem riaEs_slice_schwarz {u v F k : ℝ} (huv : u ≤ v) (hF : 0 ≤ F) (hk : 0 ≤ k)
    {w a : ℝ → ℝ} (hw : ContinuousOn w (Icc u v)) (ha : ContinuousOn a (Icc u v))
    (hkernel : (∫ t in u..v, (w t)^2) ≤ k^2)
    (hflux : (∫ t in u..v, (a t)^2) ≤ F) :
    (∫ t in u..v, |w t| *|a t|) ≤ k*Real.sqrt F := by
  have hcs := interval_schwarz huv hw.abs ha.abs
  simp_rw [sq_abs] at hcs
  have hW : 0 ≤ ∫ t in u..v, (w t)^2 := intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
  have hA : 0 ≤ ∫ t in u..v, (a t)^2 := intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
  have hm := mul_le_mul hkernel hflux hA (sq_nonneg k)
  have hs := Real.sq_sqrt hF
  have hpos : 0 ≤ k*Real.sqrt F := mul_nonneg hk (Real.sqrt_nonneg _)
  nlinarith only [hcs,hm,hs,hpos,sq_nonneg ((∫ t in u..v, |w t| *|a t|)+k*Real.sqrt F)]

/-- Graph node RIA-ES: integrate the incoming
Schwarz slices in the Fubini order used by the source. All kernels and fluxes
are on the closed triangle; no global smoothness premise is needed. -/
theorem riaEs_incoming_schwarz {u v F : ℝ} (huv : u ≤ v) (hF : 0 ≤ F)
    {w a : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hw : ContinuousOn w (centreTriangle u v)) (ha : ContinuousOn a (centreTriangle u v))
    (hk : ContinuousOn k (Icc u v)) (hk0 : ∀ t ∈ Icc u v, 0 ≤ k t)
    (hkernel : ∀ t ∈ Icc u v, (∫ s in u..t, (w (s,t))^2) ≤ (k t)^2)
    (hflux : ∀ t ∈ Icc u v, (∫ s in u..t, (a (s,t))^2) ≤ F) :
    (∫ s in u..v, ∫ t in s..v, |w (s,t)| *|a (s,t)|) ≤
      Real.sqrt F*(∫ t in u..v, k t) := by
  have hc : ContinuousOn (fun p => |w p| *|a p|) (centreTriangle u v) := hw.abs.mul ha.abs
  rw [riaIe_triangle_swap huv hc]
  have hle := intervalIntegral.integral_mono_on huv (riaEs_incoming_inner_integrable huv hc)
    ((hk.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) huv) (fun t ht => by
      have hm : MapsTo (fun s => (s,t)) (Icc u t) (centreTriangle u v) := fun s hs => ⟨hs.1,hs.2,ht.2⟩
      exact riaEs_slice_schwarz ht.1 hF (hk0 t ht) (hw.comp (by fun_prop) hm)
        (ha.comp (by fun_prop) hm) (hkernel t ht) (hflux t ht))
  simp only [Pi.mul_apply] at hle
  rw [intervalIntegral.integral_mul_const] at hle
  nlinarith only [hle]

/-- Graph node RIA-ES: integrate outgoing Schwarz
slices with the source's w1 and w2 kernels. -/
theorem riaEs_outgoing_schwarz {u v F : ℝ} (huv : u ≤ v) (hF : 0 ≤ F)
    {w b : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hw : ContinuousOn w (centreTriangle u v)) (hb : ContinuousOn b (centreTriangle u v))
    (hk : ContinuousOn k (Icc u v)) (hk0 : ∀ s ∈ Icc u v, 0 ≤ k s)
    (hkernel : ∀ s ∈ Icc u v, (∫ t in s..v, (w (s,t))^2) ≤ (k s)^2)
    (hflux : ∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..v, ∫ t in s..v, |w (s,t)| *|b (s,t)|) ≤
      Real.sqrt F*(∫ s in u..v, k s) := by
  have hc : ContinuousOn (fun p => |w p| *|b p|) (centreTriangle u v) := hw.abs.mul hb.abs
  have hle := intervalIntegral.integral_mono_on huv (riaIe_inner_integrable huv hc)
    ((hk.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) huv) (fun s hs => by
      have hm : MapsTo (fun t => (s,t)) (Icc s v) (centreTriangle u v) := fun t ht => ⟨hs.1,ht.1,ht.2⟩
      exact riaEs_slice_schwarz hs.2 hF (hk0 s hs) (hw.comp (by fun_prop) hm)
        (hb.comp (by fun_prop) hm) (hkernel s hs) (hflux s hs))
  simp only [Pi.mul_apply] at hle
  rw [intervalIntegral.integral_mul_const] at hle
  nlinarith only [hle]

end CriticalCollapse.Ri211
