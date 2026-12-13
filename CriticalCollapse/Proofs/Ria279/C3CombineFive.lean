module

public import CriticalCollapse.Proofs.Ria279.C3Groups
public import CriticalCollapse.Proofs.Ria279.C3SourceIdentity

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact

/-- Graph node RIB-C3R, exact five-group identity (RI-GAPS-B L196–202). -/
theorem ribC3r_groupedIdentity {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D r)) p =
      -ribC3rScalarA D r φ c p-2*ribC3rScalarB D r φ c p+ribC3rLapse D Ω r c p := by
  have hh := ribC3r_sourceIdentity (c := c) hs hD0 hp
  dsimp only [ribC3rScalarA,ribC3rScalarB,ribC3rLapse]
  nlinarith only [hh]

/-- Graph node RIB-C3R, final coefficient combination (RI-GAPS-B L205–218). -/
theorem ribC3r_combine {a b l W CSa CSb CL U V d : ℝ}
    (hU : 0 < U) (hV : 0 < V)
    (he : W = -a-2*b+l)
    (ha : |a| ≤ CSa*(U/V)^d*(U/V)^2)
    (hb : |b| ≤ CSb*(U/V)^d*(U/V)^2)
    (hl : |l| ≤ CL*(U/V)^d*(U/V)^2) :
    |W| ≤ (CSa+2*CSb+CL)*U^(d+2)*V^(-d-2) := by
  have h1 := abs_add_le (-a-2*b) l
  have h2 := abs_sub (-a) (2*b)
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h2
  have hh : |W| ≤ (CSa+2*CSb+CL)*(U/V)^d*(U/V)^2 := by
    rw [he]
    nlinarith only [h1,h2,ha,hb,hl]
  calc
    _ ≤ (CSa+2*CSb+CL)*(U/V)^d*(U/V)^2 := hh
    _ = (CSa+2*CSb+CL)*(U/V)^(d+2) := by
      rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]; ring
    _ = _ := by
      rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le]
      rw [show -(d+2) = -d-2 by ring]
      ring

end CriticalCollapse.Ria279
