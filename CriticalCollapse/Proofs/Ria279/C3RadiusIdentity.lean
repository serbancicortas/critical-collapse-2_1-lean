module

public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-C3R, differentiated Ray equation
(RI-GAPS-B L191–199; arXiv v1 L.1248–1251): the complete third outgoing
radius identity from the frozen Ray-v equation on D. C3 radius and C2
lapse/scalar regularity already belong to the solution contract. -/
theorem ribC3r_rayDerivative {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let L := partialV D (fun q => Real.log (Ω q))
    partialV D (partialV D (partialV D r)) p =
      -partialV D r p*(partialV D φ p)^2-
        2*r p*partialV D φ p*partialV D (partialV D φ) p+
        partialV D (partialV D r) p*L p+partialV D r p*partialV D L p := by
  intro L
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have he : EqOn (partialV D (partialV D r))
      (fun q => L q*partialV D r q-r q*(partialV D φ q)^2) D := by
    intro q hq
    have hh := (BPIds2.gt04_constraints_of_ray hs.2.1 hr2 (hs.2.2.1.of_le (by norm_num))
      hq (hs.2.2.2.2.2.1 q hq) (hs.2.2.2.2.2.2 q hq).2.2.2.1
      (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
    dsimp only [GT03.constraintV] at hh
    dsimp only [L]
    linarith only [hh]
  have dL := differentiableWithinAt_partialV hlog hs.2.1 hp
  have dr := hr3.differentiableOn (by norm_num) p hp
  have drv := differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dfv := differentiableWithinAt_partialV hφ2 hs.2.1 hp
  have hs1 := partialV_sub (hs.2.1 p hp) (dL.mul drv) (dr.mul (dfv.pow 2))
  have hm1 := partialV_mul (hs.2.1 p hp) dL drv
  have hm2 := partialV_mul (hs.2.1 p hp) dr (dfv.pow 2)
  simp only [Pi.mul_def,Pi.pow_apply] at hs1 hm1 hm2
  have ePow : (partialV D φ)^2 = (fun q => (partialV D φ q)^2) := by
    funext q
    exact Pi.pow_apply (partialV D φ) 2 q
  rw [ePow] at hm2
  rw [partialV_congr he hp,hs1,hm1,hm2,partialV_sq (hs.2.1 p hp) dfv]
  dsimp only [L]
  ring

/-- Graph node RIB-C3R, background subtraction (RI-GAPS-B L196–205):
all five cancellation groups of equation (2.3.1), without dropping
any of the scalar terms. -/
theorem ribC3r_subtraction_algebra {r rG rv rvv L Lv LGv a g h k A C p e w : ℝ}
    (hp : p = rv-1/2) (he : e = r-rG) (hA : A = a-g) (hC : C = h-k)
    (hw : w = -rv*a^2-2*r*a*h+rvv*L+rv*Lv)
    (hGar : 0 = -(1/2)*g^2-2*rG*g*k+(1/2)*LGv) :
    w = -(p*a^2+(1/2)*A*(2*g+A))-
      2*(e*a*h+rG*(A*h+g*C))+rvv*L+p*Lv+(1/2)*(Lv-LGv) := by
  rw [hp,he,hA,hC,hw]
  linear_combination -hGar

end CriticalCollapse.Ria279
