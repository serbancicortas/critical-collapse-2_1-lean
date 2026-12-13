module

public import CriticalCollapse.Proofs.RiiOwnerC.WeightedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

private theorem sixTerm_abs_bound (a b c d e f : ℝ) :
    |a-b-c+d+e+f| ≤ |a|+|b|+|c|+|d|+|e|+|f| := by
  have h1 := abs_sub a b
  have h2 := abs_sub (a-b) c
  have h3 := abs_add_le (a-b-c) d
  have h4 := abs_add_le (a-b-c+d) e
  have h5 := abs_add_le (a-b-c+d+e) f
  linarith only [h1,h2,h3,h4,h5]

/-- Auxiliary algebra for graph node RII-D3PHI (RII-MAIN-GAPS 7.4):
the differentiated inverse-square-root scalar source is bounded by precisely
the six polynomial groups that are integrated in the source argument. -/
theorem scalarThird_polynomial_bound
    {i5 i3 i1 h h' h'' p p' p'' B I5 I3 I1 H1 H2 H3 P0 P1 P2 : ℝ}
    (hB : 1 ≤ B) (hI5 : 0 ≤ I5) (hI3 : 0 ≤ I3) (hI1 : 0 ≤ I1)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (hH3 : 0 ≤ H3)
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hi5 : |i5| ≤ B*I5) (hi3 : |i3| ≤ B*I3) (hi1 : |i1| ≤ B*I1)
    (hh : |h| ≤ B*H1) (hh' : |h'| ≤ B*H2) (hh'' : |h''| ≤ B*H3)
    (hp : |p| ≤ B*P0) (hp' : |p'| ≤ B*P1) (hp'' : |p''| ≤ B*P2) :
    |((3/8:ℝ)*i5*h^2 - (1/4:ℝ)*i3*h')*h*p -
      (1/2:ℝ)*i3*h*(h'*p+h*p') + (1/2:ℝ)*i1*(h''*p+2*h'*p'+h*p'')| ≤
      B^5 * (I5*H1^3*P0 + 3*I3*H1*H2*P0 + I3*H1^2*P1 +
        I1*H3*P0 + 2*I1*H2*P1 + I1*H1*P2) := by
  have hB0 : 0 ≤ B := by linarith
  have ht := sixTerm_abs_bound ((3/8:ℝ)*i5*h^3*p) ((3/4:ℝ)*i3*h*h'*p)
    ((1/2:ℝ)*i3*h^2*p') ((1/2:ℝ)*i1*h''*p) (i1*h'*p') ((1/2:ℝ)*i1*h*p'')
  have he : ((3/8:ℝ)*i5*h^2 - (1/4:ℝ)*i3*h')*h*p -
      (1/2:ℝ)*i3*h*(h'*p+h*p') + (1/2:ℝ)*i1*(h''*p+2*h'*p'+h*p'') =
      (3/8:ℝ)*i5*h^3*p - (3/4:ℝ)*i3*h*h'*p - (1/2:ℝ)*i3*h^2*p' +
        (1/2:ℝ)*i1*h''*p + i1*h'*p' + (1/2:ℝ)*i1*h*p'' := by ring
  rw [he]
  apply ht.trans
  simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<3/8),
    abs_of_pos (by norm_num : (0:ℝ)<3/4), abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _ ≤ (3/8:ℝ)*(B*I5)*(B*H1)^3*(B*P0) + (3/4:ℝ)*(B*I3)*(B*H1)*(B*H2)*(B*P0) +
        (1/2:ℝ)*(B*I3)*(B*H1)^2*(B*P1) + (1/2:ℝ)*(B*I1)*(B*H3)*(B*P0) +
        (B*I1)*(B*H2)*(B*P1) + (1/2:ℝ)*(B*I1)*(B*H1)*(B*P2) := by gcongr
    _ = B^5*((3/8:ℝ)*I5*H1^3*P0) + B^4*((3/4:ℝ)*I3*H1*H2*P0 + (1/2:ℝ)*I3*H1^2*P1) +
        B^3*((1/2:ℝ)*I1*H3*P0 + I1*H2*P1 + (1/2:ℝ)*I1*H1*P2) := by ring
    _ ≤ B^5*((3/8:ℝ)*I5*H1^3*P0) + B^5*((3/4:ℝ)*I3*H1*H2*P0 + (1/2:ℝ)*I3*H1^2*P1) +
        B^5*((1/2:ℝ)*I1*H3*P0 + I1*H2*P1 + (1/2:ℝ)*I1*H1*P2) := by
      gcongr <;> norm_num
    _ ≤ _ := by
      have hslack : 0 ≤ B^5 * ((5/8:ℝ)*I5*H1^3*P0 + (9/4:ℝ)*I3*H1*H2*P0 +
        (1/2:ℝ)*I3*H1^2*P1 + (1/2:ℝ)*I1*H3*P0 + I1*H2*P1 + (1/2:ℝ)*I1*H1*P2) := by positivity
      nlinarith only [hslack]

end CriticalCollapse.RiiOwnerC
