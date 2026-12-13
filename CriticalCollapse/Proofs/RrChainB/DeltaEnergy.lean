module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem
public import CriticalCollapse.Proofs.Ri211.IntegralTools
public import CriticalCollapse.Proofs.Rrx294.EnergyClosure
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps

/-- P63-65-RERUNS §3.3 (E), RR-63D-C2 §2.3: the delta scalar energy
on the truncated characteristic domain, with its incoming upper endpoint
min(v,u_epsilon). -/
noncomputable def deltaEnergy (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (uE : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ v in p.1..p.2, (partialV D f (p.1,v))^2)+
    ∫ u in p.1..min p.2 uE, (partialU D f (u,p.2))^2

/-- Graph node RR-63-C, borderline term F3 (P63-65-RERUNS §3.3):
the exact energy exponent cancels and leaves the strictly positive margin
theta/n, without changing the source loss. -/
theorem rr63C_borderlineExponent {n : ℕ} {c theta : ℝ} (hn : 4 ≤ n)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (ht : 0 < theta) :
    let alpha := c^2*(c^2+1)
    let delta := 1+alpha/(2*c^2)-alpha
    2*delta = 3-c^2-2*c^4 ∧
      c^2+3-(c^2+1)*(2*c^2+2*theta)-2*delta+4*theta = theta/(n : ℝ) ∧
      0 < theta/(n : ℝ) := by
  dsimp only
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c^2 := by rw [hc]; exact div_pos (by linarith only [hn4]) (by positivity)
  have hcn : c ≠ 0 := by intro h; simp [h] at hc0
  have hdelta : 2*(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)) = 3-c^2-2*c^4 := by
    field_simp [hcn]
    ring
  refine ⟨hdelta,?_,div_pos ht hn0⟩
  rw [hdelta,show c^4 = (c^2)^2 by ring,hc]
  field_simp
  ring

/-- Graph node RR-63-DB, D0 (RR-63D-64C1 §1.3): Cauchy–Schwarz
for the actual truncated delta energy. This analytic helper retains the
radius and epsilon factors; it does not assume the D0 conclusion. -/
theorem rr63Db_c0_from_deltaEnergy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v uE R C eps delta : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (he : 0 ≤ eps)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hgap : v-u ≤ 4*R)
    (hE : deltaEnergy D f uE (u,v) ≤ C*eps^2*R*|u|^(2*delta)) :
    |f (u,v)| ≤ 2*Real.sqrt C*eps*R*|u|^delta := by
  have hc : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn).comp (by fun_prop) hseg
  have hi := Energy2.integral_partialV_segment hD (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hs := Ri211.interval_schwarz huv (f := fun _ => (1 : ℝ))
    (g := fun t => partialV D f (u,t)) continuousOn_const hc
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  rw [hi] at hs
  have hnon : 0 ≤ ∫ t in u..min v uE, (partialU D f (t,v))^2 :=
    intervalIntegral.integral_nonneg (le_min huv huE) (fun _ _ => sq_nonneg _)
  have hflux : (∫ t in u..v, (partialV D f (u,t))^2) ≤ C*eps^2*R*|u|^(2*delta) := by
    dsimp [deltaEnergy] at hE
    linarith only [hE,hnon]
  have hh := mul_le_mul_of_nonneg_left hflux (sub_nonneg.mpr huv)
  have hg := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ C*eps^2*R*|u|^(2*delta) by positivity)
  have hp : |u|^(2*delta) = (|u|^delta)^2 := by
    rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg u)]
    congr 1
    ring
  have hsq : (2*Real.sqrt C*eps*R*|u|^delta)^2 = 4*C*eps^2*R^2*|u|^(2*delta) := by
    rw [hp]
    calc
      _ = 4*(Real.sqrt C)^2*eps^2*R^2*(|u|^delta)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hC]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt C*eps*R*|u|^delta)).1
  rw [sq_abs,hsq]
  nlinarith only [hs,hh,hg]

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4): once the qualitative
supremum is finite, the half-size coefficient is absorbed. This is the
scalar absorption step, not an assumption of the improved energy estimate. -/
theorem rr63Dc2I2_absorb {M E C1 C2 theta eps W U a : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hineq : M ≤ C1*theta⁻¹^2+C2*U^a*M)
    (hsmall : C2*U^a ≤ 1/2) (hE : E ≤ eps^2*W*M) :
    E ≤ 2*C1*theta⁻¹^2*eps^2*W := by
  have hbound := Rrx294.strip2_absorbFinite hM hsmall hineq
  have H := mul_le_mul_of_nonneg_left hbound (show 0 ≤ eps^2*W by positivity)
  nlinarith only [hE,H]

end CriticalCollapse.RrChainB
