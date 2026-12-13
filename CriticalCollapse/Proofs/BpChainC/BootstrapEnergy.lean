module

public import CriticalCollapse.Proofs.BpChainC.PerturbationGeometry
public import CriticalCollapse.Proofs.BpChainB.InitialLapse
public import CriticalCollapse.Proofs.BpChainB.RegionEnergy

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory Model2

/-- BP-PERT#improve-A0-A2-A1,: the actual
weighted scalar energy is bounded by the two unweighted energies. This
analytic lemma integrates the square inequality, rather than assuming it. -/
theorem bpPert_theta_energy_split {v b : ℝ} {theta theta0 dv : ℝ → ℝ}
    (hv : 0 ≤ v) (ht : ContinuousOn theta (Icc 0 v))
    (ht0 : ContinuousOn theta0 (Icc 0 v)) (hd : ContinuousOn dv (Icc 0 v))
    (hdv : ∀ t ∈ Icc 0 v, 0 ≤ dv t ∧ dv t ≤ 10 * Real.exp (-b)) :
    (∫ t in (0 : ℝ)..v, theta t ^ 2 * dv t) ≤
      20 * Real.exp (-b) * ((∫ t in (0 : ℝ)..v, (theta t - theta0 t)^2) +
        ∫ t in (0 : ℝ)..v, theta0 t ^ 2) := by
  have hc := ((ht.sub ht0).pow 2).add (ht0.pow 2)
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun t => 20*Real.exp (-b)*((theta t-theta0 t)^2+theta0 t^2)) hv
    (((ht.pow 2).mul hd).intervalIntegrable_of_Icc hv)
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hv) (fun t ht' => ?_)
  · simp only [Pi.mul_apply,Pi.pow_apply] at hh
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (f := fun t => (theta t-theta0 t)^2) (g := fun t => theta0 t^2)
        (((ht.sub ht0).pow 2).intervalIntegrable_of_Icc hv)
        ((ht0.pow 2).intervalIntegrable_of_Icc hv)] at hh
    exact hh
  · calc
      theta t ^ 2 * dv t ≤ theta t ^ 2 * (10 * Real.exp (-b)) :=
        mul_le_mul_of_nonneg_left (hdv t ht').2 (sq_nonneg _)
      _ ≤ 20 * Real.exp (-b) * ((theta t - theta0 t)^2 + theta0 t^2) := by
        nlinarith only [mul_nonneg (Real.exp_pos (-b)).le (sq_nonneg (theta t - 2*theta0 t))]

/-- BP-PERT#improve-A0-A2-A1, L.667-668: A3 and BG3 give the
intermediate energy estimate with the source constants 2000 and 10^6. -/
theorem bpPert_theta_energy_bootstrap {p : ℕ} {lam v b L U g : ℝ}
    {theta theta0 dv : ℝ → ℝ} (hv : 0 ≤ v)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hg : 0 ≤ g)
    (ht : ContinuousOn theta (Icc 0 v)) (ht0 : ContinuousOn theta0 (Icc 0 v))
    (hd : ContinuousOn dv (Icc 0 v))
    (hdv : ∀ t ∈ Icc 0 v, 0 ≤ dv t ∧ dv t ≤ 10 * Real.exp (-b))
    (hA3 : (∫ t in (0 : ℝ)..v, (theta t - theta0 t)^2) ≤
      100 * lam^2 * v^(2*p+1) * Real.exp (2*b))
    (hBG3 : (∫ t in (0 : ℝ)..v, theta0 t^2) ≤ 40000 * L * v * U * g) :
    (∫ t in (0 : ℝ)..v, theta t^2 * dv t) ≤
      2000 * lam^2 * v^(2*p+1) * Real.exp b +
        1000000 * L * v * U * Real.exp (-b) * g := by
  have hh := (bpPert_theta_energy_split hv ht ht0 hd hdv).trans
    (mul_le_mul_of_nonneg_left (add_le_add hA3 hBG3) (by positivity))
  have he : Real.exp (-b) * Real.exp (2*b) = Real.exp b := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ _ := hh
    _ = 2000 * lam^2 * v^(2*p+1) * Real.exp b +
        800000 * L * v * U * Real.exp (-b) * g := by
      ring_nf
      rw [← he]
      ring
    _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ L*v*U*g) (Real.exp_pos (-b)).le]

/-- BP-PERT#improve-A0-A2-A1, L.668: the squared P-lambda
condition and S5 absorb both contributions to the actual energy. The
parameter U is the fixed |u0|; x is the variable |u|. -/
theorem bpPert_theta_energy_absorb {p : ℕ} (hp : 2 ≤ p)
    {lam v b L x U g E : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hxU : x ≤ U) (hg : 0 ≤ g)
    (hP2 : lam^2 * v^(2*p+1) ≤
      Real.exp (-2*b) * x^(1+1/(5*p) : ℝ) * g * v^(1/2 : ℝ))
    (hE : E ≤ 2000 * lam^2 * v^(2*p+1) * Real.exp b +
      1000000 * L * v * x * Real.exp (-b) * g)
    (hS5 : 2000 * v^(1/6 : ℝ) * U^(1/(5*p) : ℝ) +
      1000000 * L * v^(2/3 : ℝ) ≤ 1) :
    E ≤ Real.exp (-b) * v^(1/3 : ℝ) * x * g := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow : x^(1+1/(5*p) : ℝ) = x*x^(1/(5*p) : ℝ) := by
    rw [Real.rpow_add' hx (by positivity : (1 : ℝ)+1/(5*p) ≠ 0),Real.rpow_one]
  have he : Real.exp (-2*b) * Real.exp b = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hPu := Real.rpow_le_rpow hx hxU (by positivity : (0 : ℝ) ≤ 1/(5*p))
  have hP := mul_le_mul_of_nonneg_right hP2 (show 0 ≤ 2000*Real.exp b by positivity)
  rw [hpow] at hP
  have hvHalf : v^(1/2 : ℝ) = v^(1/3 : ℝ)*v^(1/6 : ℝ) := by
    rw [← Real.rpow_add' hv (by norm_num : (1/3 : ℝ)+1/6 ≠ 0)]; norm_num
  have hvOne : v = v^(1/3 : ℝ)*v^(2/3 : ℝ) := by
    rw [← Real.rpow_add' hv (by norm_num : (1/3 : ℝ)+2/3 ≠ 0)]; norm_num
  have hFirst : 2000*lam^2*v^(2*p+1)*Real.exp b ≤
      Real.exp (-b)*v^(1/3 : ℝ)*x*g*(2000*v^(1/6 : ℝ)*U^(1/(5*p) : ℝ)) := by
    calc
      _ ≤ 2000*(Real.exp (-2*b)*x*x^(1/(5*p) : ℝ)*g*v^(1/2 : ℝ))*Real.exp b := by
        nlinarith only [hP]
      _ = Real.exp (-b)*v^(1/3 : ℝ)*x*g*(2000*v^(1/6 : ℝ)*x^(1/(5*p) : ℝ)) := by
        rw [hvHalf]; linear_combination 2000*x*x^(1/(5*p) : ℝ)*g*(v^(1/3 : ℝ)*v^(1/6 : ℝ))*he
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hPu (by positivity)) (by positivity)
  have hS := mul_le_mul_of_nonneg_left hS5
    (show 0 ≤ Real.exp (-b)*v^(1/3 : ℝ)*x*g by positivity)
  have hSecond : 1000000*L*v*x*Real.exp (-b)*g =
      Real.exp (-b)*v^(1/3 : ℝ)*x*g*(1000000*L*v^(2/3 : ℝ)) := by
    linear_combination (1000000*L*x*Real.exp (-b)*g)*hvOne
  rw [hSecond] at hE
  nlinarith only [hFirst,hE,hS]

/-- BP-PERT#improve-A0-A2-A1, L.669-672: the actual Ray-v lapse
ratio and intermediate energy improve A2 to constant two. All derivatives
remain within the original solution domain. -/
theorem bpPert_gamma_improved {L u v b g : ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : v ∈ Icc (0 : ℝ) 1) (hg : 0 < g)
    (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t))
    (hzero : renormLapse D O r (u,0) = g)
    (hE : (∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t)^2 * partialV D r (u,t)) ≤
      Real.exp (-b)*v^(1/3 : ℝ)*|u| *g)
    (hsmall : Real.exp (-b)*v^(1/3 : ℝ)*|u| *g ≤ 1) :
    |renormLapse D O r (u,v)-g| ≤
      2*Real.exp (-b)*v^(1/4 : ℝ)*|u| *g^2 := by
  have hratio := BpChainB.bpPert_initialData_lapse_ratio hs hv.1 hseg hr hdv (hE.trans hsmall)
  rw [hzero] at hratio
  have hnonneg : 0 ≤ renormLapse D O r (u,v)-g := by
    have h := (le_div_iff₀ hg).mp (by linarith [hratio.1] : (1 : ℝ) ≤ renormLapse D O r (u,v)/g)
    linarith
  rw [abs_of_nonneg hnonneg]
  have hdiff := (mul_le_mul_of_nonneg_right hratio.2 hg.le)
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hv.1 hv.2
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1/3)
  have hbound := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 2*Real.exp (-b)*|u| *g^2 by positivity)
  have he := mul_le_mul_of_nonneg_right hE (show 0 ≤ 2*g by positivity)
  field_simp at hdiff
  nlinarith only [hdiff,he,hbound]

end CriticalCollapse.BpChainC
