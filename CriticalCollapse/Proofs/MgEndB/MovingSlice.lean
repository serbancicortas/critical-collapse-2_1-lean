module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory

/-- MG-PSIp#gronwall: a continuous density integrated from a fixed
radial cutoff to a continuous moving outer radius is continuous in time.
The density is required only on the actual closed slice region. -/
theorem moving_slice_continuous {F : ℝ×ℝ → ℝ} {b : ℝ → ℝ} {T ε : ℝ}
    (hb : ContinuousOn b (Icc 0 T)) (hε : ∀ s ∈ Icc 0 T, ε ≤ b s)
    (hF : ContinuousOn F {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ Icc ε (b q.1)}) :
    ContinuousOn (fun s => ∫ y in ε..b s, F (s,y)) (Icc 0 T) := by
  let K := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) 1
  let Z : ℝ×ℝ → ℝ := fun p => F (p.1,(b p.1-ε)*p.2+ε)
  have hbc : ContinuousOn (fun p:ℝ×ℝ => b p.1) K :=
    hb.comp continuousOn_fst (fun _ hp => hp.1)
  have hmap : MapsTo (fun p:ℝ×ℝ => (p.1,(b p.1-ε)*p.2+ε)) K
      {q | q.1 ∈ Icc 0 T ∧ q.2 ∈ Icc ε (b q.1)} := by
    intro p hp
    have hh := hε p.1 hp.1
    exact ⟨hp.1,by dsimp only; constructor <;> nlinarith only [hh,hp.2.1,hp.2.2]⟩
  have hZ : ContinuousOn Z K := hF.comp
    (continuousOn_fst.prodMk (((hbc.sub continuousOn_const).mul continuousOn_snd).add continuousOn_const)) hmap
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hZ
  have hZy : ∀ s ∈ Icc 0 T, ContinuousOn (fun y => Z (s,y)) (Icc 0 1) := by
    intro s hs
    exact hZ.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hs,hy⟩)
  have hZs : ∀ y ∈ Icc 0 1, ContinuousOn (fun s => Z (s,y)) (Icc 0 T) := by
    intro y hy
    exact hZ.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs,hy⟩)
  have hI : ContinuousOn (fun s => ∫ y in Ioc (0:ℝ) 1, Z (s,y)) (Icc 0 T) := by
    apply MeasureTheory.continuousOn_of_dominated (bound := fun _ => C)
    · intro s hs
      exact ((hZy s hs).intervalIntegrable_of_Icc (μ := volume) (by norm_num)).1.aestronglyMeasurable
    · intro s hs
      exact ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => hC (s,y) ⟨hs,⟨hy.1.le,hy.2⟩⟩)
    · exact integrableOn_const (μ := volume) (measure_Ioc_lt_top (a:=0) (b:=1)).ne
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => hZs y ⟨hy.1.le,hy.2⟩)
  have hI' : ContinuousOn (fun s => ∫ y in (0:ℝ)..1, Z (s,y)) (Icc 0 T) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hI
  have hprod := (hb.sub (continuousOn_const : ContinuousOn (fun _:ℝ => ε) (Icc 0 T))).mul hI'
  apply hprod.congr
  intro s hs
  have hh := intervalIntegral.smul_integral_comp_mul_add (f := fun y => F (s,y))
    (a:=0) (b:=1) (b s-ε) ε
  simpa only [Pi.mul_apply,Pi.sub_apply,Z,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] using hh.symm

end CriticalCollapse.MgEndB
