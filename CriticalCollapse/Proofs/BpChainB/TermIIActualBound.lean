module

public import CriticalCollapse.Proofs.BpChainB.TermIIActualSlice
public import CriticalCollapse.Proofs.BpChainB.TermIIAIntegration
public import CriticalCollapse.Proofs.BpChainB.TermIIBIntegration

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms (4.2),: complete
Term II integration from a3, the actual cone weights, compact incoming
scalar energy and P1-P3, with the exact source constants. -/
theorem termII_bound_of_refined {p : ℕ} (hp : 2 ≤ p)
    {u0 u v L A s lam : ℝ} {b gamma x q : ℝ → ℝ} {dR phiU : ℝ × ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hbc : ContinuousOn b (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u))
    (hdc : ContinuousOn dR (Icc u0 u ×ˢ Icc 0 v))
    (hpc : ContinuousOn phiU (Icc u0 u ×ˢ Icc 0 v))
    (hg : ∀ t ∈ Icc u0 u, 0 < gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ (max 1 |u0|)^(1/10 : ℝ))
    (hF1 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, Real.exp (-b t) ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*s^2)
    (hP1 : v^p ≤ |u|) (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1)
    (hP2 : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, lam^2*z^(2*p+1/2 : ℝ) ≤
      Real.exp (-b t)^2*|t| *q t*gamma t)
    (ha3 : ∀ a ∈ Icc u0 u ×ˢ Icc 0 v, |dR a| ≤
      M1 L*|lam| *a.2^(p+2)*Real.exp (-b a.1)*x a.1+200*lam^2*a.2^(2*p+2))
    (henergy : ∀ z ∈ Icc 0 v,
      (∫ t in u0..u, |t| *(gamma t)⁻¹*(phiU (t,z))^2) ≤ 50*L*|u0|^2) :
    (∫ z in (0 : ℝ)..v,
      (∫ t in u0..u, 2*|t|^(-3/2 : ℝ)*|dR (t,z)| *|phiU (t,z)| *Real.exp (-b t))^2) ≤
      (185000000000*L^2*A^2*|u0|^(-2 : ℝ)*(max 0 (Real.log |u0|)+p) +
      7600000*L*A^2*(max 1 |u0|)^(1/10 : ℝ))*v^(3 : ℝ)*
      (lam^2*v^(2*p+3/2 : ℝ)) := by
  let K := Icc u0 u ×ˢ Icc 0 v
  let C := 1638400000000*L^2*A^2/|u0|^2
  let F := fun z => C*lam^2*z^(2*p+4)*s^2*Real.log (|u0|/|u|)
  let G := fun z => 64000000*L*A^2*(max 1 |u0|)^(1/10 : ℝ)*lam^2*z^(2*p+7/2 : ℝ)
  have hU : 0 < |u0| := abs_pos.mpr (hu.1.trans_lt hu.2).ne
  have hur : 0 < |u| := abs_pos.mpr hu.2.ne
  have huU : |u| ≤ |u0| := by
    rw [abs_of_neg hu.2,abs_of_neg (hu.1.trans_lt hu.2)]
    linarith only [hu.1]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFc : ContinuousOn F (Icc 0 v) := by dsimp [F]; fun_prop
  have hGc : ContinuousOn G (Icc 0 v) :=
    (continuousOn_id.rpow_const (fun z hz => Or.inr (by positivity))).const_mul _
  have hbcR : ContinuousOn (fun a : ℝ × ℝ => b a.1) K :=
    hbc.comp continuous_fst.continuousOn (fun a ha => ha.1)
  have hpowR : ContinuousOn (fun a : ℝ × ℝ => |a.1|^(-3/2 : ℝ)) K :=
    continuous_fst.continuousOn.abs.rpow_const
      (fun a ha => Or.inl (abs_pos.mpr (ha.1.2.trans_lt hu.2).ne).ne')
  have hJc := incoming_integral_continuous hu.1
    ((((hpowR.const_mul 2).mul hdc.abs).mul hpc.abs).mul hbcR.neg.rexp)
  have hslice : ∀ z ∈ Icc 0 v,
      (∫ t in u0..u, 2*|t|^(-3/2 : ℝ)*|dR (t,z)| *|phiU (t,z)| *Real.exp (-b t))^2 ≤ F z+G z := by
    intro z hz
    exact termII_actual_slice hu hz.1 hL hA (by positivity) hbc hgc hxc
      (hdc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩))
      (hpc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hz⟩))
      hg hq hF1 hF3 hF7 (fun t ht => hP2 t ht z hz)
      (fun t ht => ha3 (t,z) ⟨ht,hz⟩) (henergy z hz)
  have hi := intervalIntegral.integral_mono_on hv
    ((hJc.pow 2).intervalIntegrable_of_Icc (μ := volume) hv)
    ((hFc.add hGc).intervalIntegrable_of_Icc (μ := volume) hv) hslice
  dsimp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hFc.intervalIntegrable_of_Icc (μ := volume) hv)
    (hGc.intervalIntegrable_of_Icc (μ := volume) hv)] at hi
  have hAint := termIIA_integrate_density hp hv hv1 hU hur huU hs hC hP1 hP3 hFc
    (fun z hz => le_rfl)
  have hBint := termIIB_integrate_density hp hv hL.le hA hGc (fun z hz => le_rfl)
  have hround : C/9 ≤ 185000000000*L^2*A^2/|u0|^2 := by
    dsimp [C]
    have hh := mul_le_mul_of_nonneg_right
      (by norm_num : (1638400000000/9 : ℝ) ≤ 185000000000)
      (show 0 ≤ L^2*A^2/|u0|^2 by positivity)
    convert hh using 1 <;> ring
  have hAr := mul_le_mul_of_nonneg_right hround
    (show 0 ≤ (max 0 (Real.log |u0|)+p)*v^3*(lam^2*v^(2*p+3/2 : ℝ)) by
      have := le_max_left 0 (Real.log |u0|)
      positivity)
  have hAr' := hAint.trans (by convert hAr using 1 <;> ring)
  have hall := hi.trans (add_le_add hAr' hBint)
  convert hall using 1
  rw [Real.rpow_neg (abs_nonneg _)]
  norm_num only [Real.rpow_two,Real.rpow_ofNat]
  ring

end CriticalCollapse.BpChainB
