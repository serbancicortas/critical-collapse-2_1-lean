module

public import CriticalCollapse.Proofs.RiiOwnerC.ThirdTransport
public import CriticalCollapse.Proofs.RiiOwnerC.WeightedJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory DoubleNull

/-- Exact weighted-jet identity for graph node #dV3-phi (arXiv v1 L.1846):
expanding both V derivatives of sqrt(r)*phi_V identifies the three lower-jet
correction terms explicitly. Every derivative is within the original domain. -/
theorem scalarThird_weighted_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hr : ∀ p ∈ D, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => Real.sqrt (r q) * partialV D φ q)) p =
      Real.sqrt (r p) * partialV D (partialV D (partialV D φ)) p +
      (r p)^(-1/2:ℝ) * partialV D r p * partialV D (partialV D φ) p +
      ((1/2:ℝ)*(r p)^(-1/2:ℝ)*partialV D (partialV D r) p -
        (1/4:ℝ)*(r p)^(-3/2:ℝ)*(partialV D r p)^2)*partialV D φ p := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hs : ContDiffOn ℝ 2 (fun q => (r q)^(1/2:ℝ)) D :=
    hr2.rpow_const_of_ne (fun p hp => (hr p hp).ne')
  have hv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  simp only [Real.sqrt_eq_rpow]
  rw [partialV2_mul hsol.2.1 hs hv hp,
    partialV2_rpow hsol.2.1 hr2 hr hp,
    partialV_rpow (hsol.2.1 p hp) (hr2.differentiableOn (by norm_num) p hp) (hr p hp)]
  norm_num
  ring

/-- Exact reconstruction for graph node #dV3-phi (arXiv v1 L.1840--1788):
the pure weighted third scalar jet equals the curve trace minus I3 and the
explicit lower-jet correction. The transport identity is proved from the
wave equation, rather than supplied as a proof-step hypothesis. -/
theorem scalarThird_weighted_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 4 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    Real.sqrt (r (u,V)) * partialV D (partialV D (partialV D φ)) (u,V) =
      partialV D (partialV D (fun q => Real.sqrt (r q) * partialV D φ q)) (a,V) -
      (∫ t in a..u, partialV D (partialV D (fun q =>
        (1/(2*Real.sqrt (r q))) * partialV D r q * partialU D φ q)) (t,V)) -
      ((r (u,V))^(-1/2:ℝ) * partialV D r (u,V) * partialV D (partialV D φ) (u,V) +
        ((1/2:ℝ)*(r (u,V))^(-1/2:ℝ)*partialV D (partialV D r) (u,V) -
          (1/4:ℝ)*(r (u,V))^(-3/2:ℝ)*(partialV D r (u,V))^2)*partialV D φ (u,V)) := by
  have hs3 : IsDoubleNullSolution 3 Λ D Ω2 r φ :=
    ⟨by norm_num, hsol.2.1, hsol.2.2.1.of_le (by norm_num), hsol.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.2⟩
  have H := scalarThird_integral hsol hcl hr hua hseg
  rw [scalarThird_weighted_identity hs3 hr (hseg u (left_mem_Icc.2 hua))] at H
  linarith only [H]

/-- Auxiliary lower-jet algebra for graph node #dV3-phi (arXiv v1 L.1846):
all correction terms have a common coefficient and exactly the three source
weight groups. No scalar third derivative estimate is an assumption. -/
theorem scalarThird_correction_polynomial
    {i1 i3 h h' v v' B I1 I3 H1 H2 P1 P2 : ℝ}
    (hB : 1 ≤ B) (hI1 : 0 ≤ I1) (hI3 : 0 ≤ I3) (hH1 : 0 ≤ H1)
    (hH2 : 0 ≤ H2) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hi1 : |i1| ≤ B*I1) (hi3 : |i3| ≤ B*I3) (hh : |h| ≤ B*H1)
    (hh' : |h'| ≤ B*H2) (hv : |v| ≤ B*P1) (hv' : |v'| ≤ B*P2) :
    |i1*h*v' + ((1/2:ℝ)*i1*h'-(1/4:ℝ)*i3*h^2)*v| ≤
      B^4*(I1*H1*P2 + I1*H2*P1 + I3*H1^2*P1) := by
  have hB0 : 0 ≤ B := by linarith only [hB]
  have he : i1*h*v' + ((1/2:ℝ)*i1*h'-(1/4:ℝ)*i3*h^2)*v =
      i1*h*v' + (1/2:ℝ)*i1*h'*v - (1/4:ℝ)*i3*h^2*v := by ring
  rw [he]
  have ht := (abs_sub (i1*h*v' + (1/2:ℝ)*i1*h'*v) ((1/4:ℝ)*i3*h^2*v)).trans
    (add_le_add (abs_add_le (i1*h*v') ((1/2:ℝ)*i1*h'*v)) (le_refl _))
  apply ht.trans
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<1/2),
    abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  calc
    _ ≤ (B*I1)*(B*H1)*(B*P2) + (1/2:ℝ)*(B*I1)*(B*H2)*(B*P1) +
        (1/4:ℝ)*(B*I3)*(B*H1)^2*(B*P1) := by gcongr
    _ = B^3*(I1*H1*P2+(1/2:ℝ)*I1*H2*P1) + B^4*((1/4:ℝ)*I3*H1^2*P1) := by ring
    _ ≤ B^4*(I1*H1*P2+(1/2:ℝ)*I1*H2*P1) + B^4*((1/4:ℝ)*I3*H1^2*P1) := by
      gcongr; norm_num
    _ ≤ _ := by
      have hslack : 0 ≤ B^4*((1/2:ℝ)*I1*H2*P1+(3/4:ℝ)*I3*H1^2*P1) := by positivity
      nlinarith only [hslack]

end CriticalCollapse.RiiOwnerC
