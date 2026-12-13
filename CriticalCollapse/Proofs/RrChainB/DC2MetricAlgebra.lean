module

public import CriticalCollapse.Proofs.Prio7.PotentialBounds
public import CriticalCollapse.Proofs.Prio7.IncomingLapse
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- RR-63-DC2 §§3.1 and 5.1: scaling the background log gamma
and adding the logarithmic difference bounds the perturbed log gamma jet. -/
theorem rr63Dc2_epsilonLogGammaBound {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    {B C eps : ℝ} {p : ℝ × ℝ} (hp : p ∈ D) (hD : UniqueDiffOn ℝ D)
    (hBG : DifferentiableWithinAt ℝ (fun q => Real.log (g q)) D p)
    (hEG : DifferentiableWithinAt ℝ (fun q => Real.log (ge q)) D p)
    (he : eps ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ C)
    (hbg : |partialV D (fun q => Real.log (g q)) p| ≤ B/|p.2|)
    (hdel : |partialV D (logarithmicGammaDifference g ge eps) p| ≤ C*eps/|p.2|) :
    |partialV D (fun q => Real.log (ge q)) p| ≤ (B+C)/|p.2| := by
  let l := fun q => Real.log (g q)
  let le := fun q => Real.log (ge q)
  let dl := logarithmicGammaDifference g ge eps
  have hdiff : partialV D dl p = partialV D le p-(1-eps)^2*partialV D l p := by
    change partialV D (fun q => le q-(eps*(2-eps)*Real.log 2+(1-eps)^2*l q)) p = _
    rw [partialV_sub (f := le)
      (g := fun q => eps*(2-eps)*Real.log 2+(1-eps)^2*l q) (hD p hp) hEG
      ((differentiableWithinAt_const _).add (hBG.const_mul _)),
      partialV_add (f := fun _ => eps*(2-eps)*Real.log 2)
        (g := fun q => (1-eps)^2*l q) (hD p hp)
        (differentiableWithinAt_const _) (hBG.const_mul _),
      GT03.partialV_const_mul _ (hD p hp) hBG]
    simp [partialV,l]
  have hId : partialV D le p = partialV D dl p+(1-eps)^2*partialV D l p := by
    linarith only [hdiff]
  have hfac : (1-eps)^2 ≤ 1 := by
    nlinarith only [mul_nonneg he.1 (show 0 ≤ 2-eps by linarith only [he.2])]
  change |partialV D le p| ≤ _
  rw [hId]
  calc
    _ ≤ |partialV D dl p|+|(1-eps)^2*partialV D l p| := abs_add_le _ _
    _ ≤ C*eps/|p.2|+B/|p.2| := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (1-eps))]
      exact add_le_add hdel
        ((mul_le_of_le_one_left (abs_nonneg _) hfac).trans hbg)
    _ ≤ _ := by
      rw [add_comm B C,add_div]
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_of_le_one_right hC he.2) (abs_nonneg _)) le_rfl

/-- RR-63-DC2 §3.1: converting the logarithmic lapse identity to the
absolute outgoing derivative gives the source weight with one theta loss. -/
theorem rr63Dc2_outgoingLapseDerivativeBound
    {D : Set (ℝ × ℝ)} {O logG r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {S Q C B K : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hO : 0 < O p) (hOd : DifferentiableWithinAt ℝ O D p)
    (hCO : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K) (hS : 0 ≤ S) (hQ : 1 ≤ Q)
    (hbound : |O p| ≤ C*S) (hrv : 1/4 ≤ partialV D r p)
    (hrvv : |partialV D (partialV D r) p| ≤ K/|p.2| * Q)
    (hlog : |partialV D logG p| ≤ B/|p.2|)
    (heq : partialV D (fun q => Real.log (O q)) p =
      partialV D logG p+partialV D (partialV D r) p/partialV D r p) :
    |partialV D O p| ≤ (C*(B+4*K))/|p.2| *S*Q := by
  have hp : 0 < partialV D r p := by linarith only [hrv]
  have hp' : (partialV D r p)⁻¹ ≤ 4 := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [hrv]
  have hQ0 := zero_le_one.trans hQ
  have hterm : |partialV D (partialV D r) p / partialV D r p| ≤ (4*K)/|p.2| * Q := by
    rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
    calc
      _ ≤ (K/|p.2| * Q)*4 := mul_le_mul hrvv hp' (inv_nonneg.mpr hp.le) (by positivity)
      _ = _ := by ring
  have htot : |partialV D (fun q => Real.log (O q)) p| ≤ (B+4*K)/|p.2| * Q := by
    rw [heq]
    have hlog' := hlog.trans (le_mul_of_one_le_right
      (show 0 ≤ B/|p.2| by positivity) hQ)
    exact (abs_add_le _ _).trans ((add_le_add hlog' hterm).trans_eq (by ring))
  have htr := GT03.partialV_log hD hOd hO.ne'
  have hId : partialV D O p = O p*partialV D (fun q => Real.log (O q)) p := by
    rw [htr,← mul_assoc,mul_inv_cancel₀ hO.ne',one_mul]
  rw [hId,abs_mul]
  calc
    _ ≤ (C*S)*((B+4*K)/|p.2| * Q) := mul_le_mul hbound htot (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- RR-63-DC2 §3.1: the second radius difference and the background
second radius jet imply the normalized epsilon outgoing radius bound. -/
theorem rr63Dc2_epsilonRadiusSecondBound {s t r V U X W B C eps : ℝ}
    {bv dv ev : ℝ} (hX : 1 ≤ X) (hV : 0 < V)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W) (ht : 0 < t) (he : eps ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hxr : X*V = U) (hsmall : r*U*X^s ≤ W)
    (hBv : |bv| ≤ B*r*X^(s+1))
    (hDv : |dv| ≤ C*eps*t⁻¹*r*X^(s+1+t)) (hve : ev = bv+dv) :
    |ev| ≤ ((B+C*t⁻¹)*W)/V*X^t := by
  have hx0 := zero_lt_one.trans_le hX
  have hQt := Real.one_le_rpow hX ht.le
  have hS0 : 0 ≤ X^(s+1) := by positivity
  have hXe : X^(s+1+t) = X^(s+1)*X^t := Real.rpow_add hx0 _ _
  have hWeight : r*X^(s+1) ≤ W/V := by
    apply (le_div_iff₀ hV).2
    rw [Real.rpow_add hx0,Real.rpow_one,mul_assoc,mul_assoc,hxr]
    convert hsmall using 1 <;> ring
  rw [hve]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ B*(r*X^(s+1))+(C*t⁻¹)*X^t*(r*X^(s+1)) := by
      have hD : |dv| ≤ (C*t⁻¹)*X^t*(r*X^(s+1)) := by
        apply hDv.trans
        rw [hXe]
        calc
          _ ≤ C*1*t⁻¹*r*(X^(s+1)*X^t) := by gcongr; exact he.2
          _ = _ := by ring
      exact add_le_add (hBv.trans_eq (by ring)) hD
    _ ≤ B*(W/V)+(C*t⁻¹)*X^t*(W/V) := by gcongr
    _ ≤ B*(W/V)*X^t+(C*t⁻¹)*X^t*(W/V) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hQt) le_rfl
    _ = _ := by ring

end CriticalCollapse.RrChainB
