module

public import CriticalCollapse.Proofs.RrChainC.FirstStripSecondScalar
public import CriticalCollapse.Proofs.RiiOwnerB.Interpolation

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set DoubleNull

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §4.2, F-3).
The real-index mixed monomial follows from the matching comparison
W^m ≤ K T by interpolation with weight 1/2. -/
theorem rr64b2Sides_mixedScalarCurvePower {X W T m q K : ℝ}
    (hX : 0 < X) (hX₁ : X ≤ 1) (hW : 0 < W) (hT : 0 < T)
    (hK : 0 ≤ K) (hcurve : W^m*T^(-1:ℝ) ≤ K) :
    X^q*(W^(m-1)*T^(-(1/2):ℝ)) ≤
      (1+K)*(X^(-(3/2):ℝ)*W^(m-2)+X^(2*q+1)) := by
  have hSquare : (W^(m/2)*T^(-(1/2):ℝ))^2 ≤ K := by
    rw [mul_pow, pow_two (W^(m/2)), pow_two (T^(-(1/2):ℝ)),
      ← Real.rpow_add hW, ← Real.rpow_add hT,
      show m/2+m/2=m by ring, show (-(1/2):ℝ)+(-(1/2)) = -1 by norm_num]
    exact hcurve
  have hκ : W^(m/2)*T^(-(1/2):ℝ) ≤ 1+K := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hSquare, hK, sq_nonneg K]
  have hM : W^(m-1)*T^(-(1/2):ℝ) ≤ (1+K)*W^((m-2)*(1/2)) := calc
    _ = (W^(m/2)*T^(-(1/2):ℝ))*W^((m-2)*(1/2)) := by
      rw [mul_right_comm, ← Real.rpow_add hW, show m/2+(m-2)*(1/2)=m-1 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκ (by positivity)
  exact RiiOwnerB.mixedMonomial_interpolate (q := q) (b := m-2) (θ := 1/2) hX hX₁ hW (by positivity)
    (by norm_num) (by norm_num) (by ring_nf; linarith) hM

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §4.2, second clause).
The mixed incoming and second outgoing derivative of the scalar field
has its C23 bound on the actual solution once the lower rows hold.
The matching comparison provides the interpolation directly. -/
theorem rr64b2Sides_mixedScalarOnFibre {Λ u s V q m K L C B A E S : ℝ}
    (hus : u ≤ s) (hs : s < 0) (hV : V ≠ 0) (hu₁ : |u| ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hVL : |V| ≤ L)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hcurve : |V|^m * |s|^(-1:ℝ) ≤ K)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) (hpi : D ⊆ closure (interior D))
    (hp : (u,V) ∈ D) (hrad : |u|/4 ≤ r (u,V))
    (hru : |partialU D r (u,V)| ≤ C+1)
    (hrv : |partialV D r (u,V)| ≤ C*(|u|^(q+2)+|V|^(2*m-1)))
    (hruv : |partialU D (partialV D r) (u,V)| ≤ C* |u|^(q+1))
    (hrvv : |partialV D (partialV D r) (u,V)| ≤
      E*(|u|^(2*q+3)+|u|^(q+2)*(|V|^(m-1)* |s|^(-(1/2):ℝ))+|V|^(2*m-2)))
    (hφu : |partialU D φ (u,V)| ≤ A* |u|^(-1:ℝ))
    (hφv : |partialV D φ (u,V)| ≤ B*(|V|^(m-1)* |u|^(-(1/2):ℝ)+|u|^(q+1)))
    (hφuv : |partialU D (partialV D φ) (u,V)| ≤
      B*(|V|^(m-1)* |u|^(-(3/2):ℝ)+|u|^q))
    (hφvv : |Real.sqrt (r (u,V))*partialV D (partialV D φ) (u,V)| ≤
      S*(|V|^(m-2)+|u|^(2*q+5/2))) :
    |partialU D (partialV D (partialV D φ)) (u,V)| ≤
      2*(3*C*B*(1+L+K^2+K*L)+C*B*(1+L)+(C+1)*(2*S)+E*A*(1+(1+K)+K))*
        (|V|^(m-2)* |u|^(-(3/2):ℝ)+|u|^(2*q+1)) :=
  rr64b2Sides_mixedScalarEstimate hus hs hV hu₁ hq hK hL hVL hC hB hA hE hS hcurve
    hsol hpi hp hrad hru hrv hruv hrvv hφu hφv hφuv hφvv
    (rr64b2Sides_mixedScalarCurvePower (abs_pos.mpr (hus.trans_lt hs).ne) hu₁
      (abs_pos.mpr hV) (abs_pos.mpr hs.ne) hK hcurve)

end CriticalCollapse.RrChainC
