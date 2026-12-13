module

public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Section4.RegionII

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData RrChainA

/-- Source-domain check for STRIP2-DT (STRIP2-CLOSE §3.1 versus
P63-65-RERUNS P4(ii)): for Lambda=-1 the epsilon curve endpoint lies
strictly below the background matching curve, for every positive epsilon
up to 1/16. Thus the full outgoing strip interval cannot be placed in the
background Region II merely by comparing its endpoints. -/
theorem strip2Dt_supplierCurveOrder {c eps : ℝ}
    (hc : (3/4 : ℝ) ≤ c^2) (heps : 0 < eps) (heps1 : eps ≤ 1/16) :
    vCurveEps c (-1) eps (uEps eps) < vCurveEps c (-1) 0 (uEps eps) := by
  have hc0 : c ≠ 0 := by intro h; subst c; norm_num at hc
  have he1 : 0 < 1-eps := by linarith only [heps1]
  have he0 : 1-eps ≠ 0 := he1.ne'
  have hce : cEps c eps ≠ 0 := mul_ne_zero he0 hc0
  have hcZero : cEps c 0 ≠ 0 := by simpa only [cEps,sub_zero,one_mul] using hc0
  have hae : (1/2 : ℝ) ≤ (cEps c eps)^2 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15/16)
      (by linarith only [heps1] : (15/16 : ℝ) ≤ 1-eps) 2
    have hp := mul_le_mul hs hc (by norm_num : (0 : ℝ) ≤ 3/4) (sq_nonneg (1-eps))
    dsimp [cEps]
    rw [mul_pow]
    norm_num at hp
    linarith only [hp]
  have haePos : 0 < (cEps c eps)^2 := by linarith only [hae]
  have hprod : eps < c^2*(cEps c eps)^2 := by
    have hp := mul_le_mul hc hae (by norm_num : (0 : ℝ) ≤ 1/2) (sq_nonneg c)
    nlinarith only [hp,heps1]
  have hd : eps/(cEps c eps)^2 < c^2 := (div_lt_iff₀ haePos).mpr hprod
  have hgap :
      (2*zEps c eps-(1/eps)*((cEps c eps)^2+2))-
        (2*zEps c 0-(1/eps)*((cEps c 0)^2+2)) =
      (2-eps)*(c^2-eps/(cEps c eps)^2) := by
    dsimp [zEps,cEps]
    field_simp
    ring
  have hexponent : 2*zEps c 0-(1/eps)*((cEps c 0)^2+2) <
      2*zEps c eps-(1/eps)*((cEps c eps)^2+2) := by
    rw [← sub_pos,hgap]
    exact mul_pos (by linarith only [heps1]) (sub_pos.mpr hd)
  have fourPow (z : ℝ) : (4 : ℝ)^z = (2 : ℝ)^(2*z) := by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  have formula (t : ℝ) (ht : cEps c t ≠ 0) :
      vCurveEps c (-1) t (uEps eps) =
        -((2 : ℝ)^(2*zEps c t-(1/eps)*((cEps c t)^2+2))) := by
    rw [rrP_curveFormula ht]
    unfold curveCoeffEps
    simp only [Real.rpow_eq_pow]
    norm_num only [abs_neg,abs_one,Real.one_rpow,mul_one]
    rw [abs_uEps,fourPow,← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num)]
    congr 2
    ring
  rw [formula eps hce,formula 0 hcZero]
  exact neg_lt_neg (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexponent)

/-- Source-domain check for STRIP2-DT: the epsilon endpoint at Lambda=-1
is not in the background Region II, regardless of the incoming cutoff.
This identifies a missing supplier-domain argument, not a counterexample
to the final data-jet inequalities. -/
theorem strip2Dt_supplierEndpointOutsideRegionII {c eps uIn : ℝ}
    (hc : (3/4 : ℝ) ≤ c^2) (heps : 0 < eps) (heps1 : eps ≤ 1/16) :
    (uEps eps,vCurveEps c (-1) eps (uEps eps)) ∉ regionII c (-1) uIn := by
  have horder := strip2Dt_supplierCurveOrder hc heps heps1
  intro hp
  have hb := hp.2.2.1
  have heq : vCurveEps c (-1) 0 (uEps eps) =
      -((4 : ℝ)^zC c*|(-1 : ℝ)|^(1/c^2)*|uEps eps|^(1+alphaC c/c^2)) := by
    simp only [vCurveEps,cEps,zEps,alphaEps,sub_zero,one_mul,zC,alphaC,Real.rpow_eq_pow]
    ring
  rw [← heq] at hb
  exact (not_lt_of_ge hb) horder

/-- Source-domain check for STRIP2-DT: the same epsilon endpoint is
outside even the closure of background Region II. Hence continuity up
to its boundary does not justify applying the Region II templates there. -/
theorem strip2Dt_supplierEndpointOutsideClosure {c eps uIn : ℝ}
    (hc : (3/4 : ℝ) ≤ c^2) (heps : 0 < eps) (heps1 : eps ≤ 1/16) :
    (uEps eps,vCurveEps c (-1) eps (uEps eps)) ∉ closure (regionII c (-1) uIn) := by
  have hc0 : c ≠ 0 := by intro h; subst c; norm_num at hc
  have hcZero : cEps c 0 ≠ 0 := by simpa only [cEps,sub_zero,one_mul] using hc0
  have hcont : Continuous (fun x : ℝ => vCurveEps c (-1) 0 x) := by
    have hp : Continuous (fun x : ℝ => |x|^(c^2+2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by positivity))
    convert hp.const_mul (-curveCoeffEps c (-1) 0) using 1
    funext x
    rw [rrP_curveFormula hcZero]
    simp only [cEps,sub_zero,one_mul]
    ring
  have hclosed : IsClosed {p : ℝ × ℝ | vCurveEps c (-1) 0 p.1 ≤ p.2} :=
    isClosed_le (hcont.comp continuous_fst) continuous_snd
  have hsubset : regionII c (-1) uIn ⊆ {p : ℝ × ℝ | vCurveEps c (-1) 0 p.1 ≤ p.2} := by
    intro p hp
    have heq : vCurveEps c (-1) 0 p.1 =
        -((4 : ℝ)^zC c*|(-1 : ℝ)|^(1/c^2)*|p.1|^(1+alphaC c/c^2)) := by
      simp only [vCurveEps,cEps,zEps,alphaEps,sub_zero,one_mul,zC,alphaC,Real.rpow_eq_pow]
      ring
    change vCurveEps c (-1) 0 p.1 ≤ p.2
    rw [heq]
    exact hp.2.2.1
  intro hp
  have hb := closure_minimal hsubset hclosed hp
  exact (not_lt_of_ge hb) (strip2Dt_supplierCurveOrder hc heps heps1)

end CriticalCollapse.RrChainC
