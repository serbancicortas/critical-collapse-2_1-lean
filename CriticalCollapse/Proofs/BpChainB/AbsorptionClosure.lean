module

public import CriticalCollapse.Proofs.BpChainB.ExcessControl
public import CriticalCollapse.Proofs.BpChainB.AbsorptionTheta

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/-- BP-PERT-a#absorption,: S8 leaves
sufficient room in both lambda coefficients of the incoming pass. -/
theorem absorption_radius_coefficients {L A U v : ℝ} (hL : 0 ≤ L)
    (hS8 : 330000*L*A*U*v ≤ 1) :
    L*A*U*v*M1 L+1050*L*Real.sqrt L ≤ M1 L ∧
    200*L*A*U*v+2*(50+16000000*L*A*U*v) ≤ 200 := by
  have hh := mul_le_mul_of_nonneg_right hS8 (mul_nonneg hL (Real.sqrt_nonneg L))
  rw [M1,radius_L_three_halves hL]
  constructor
  · nlinarith only [hh,mul_nonneg hL (Real.sqrt_nonneg L)]
  · linarith only [hS8]

/-- BP-PERT-a#absorption (3.7),:
the complete incoming integral majorant and S8/S9 yield a strict contraction
of the actual normalized excess, with the valid source bound 0.025. -/
theorem absorption_radius_pass {p : ℕ} {L A U lam v s x b T D : ℝ}
    (hL : 0 < L) (hv : 0 ≤ v) (hx : 0 ≤ x) (hT : 0 ≤ T)
    (hS8 : 330000*L*A*U*v ≤ 1) (hS9 : 26000000*L*A*(v*s) ≤ 1)
    (hD : D ≤ (L/4)*Real.exp (-b)*(
      (8+2560000)*A*T*(v*s) +
      (4*A*U*M1 L*v+4200*Real.sqrt L)*|lam| *v^(p+1)*x +
      (800*A*U*v+8*(50+16000000*L*A*U*v)/L)*lam^2*v^(2*p+1)*Real.exp b)) :
    D ≤ M1 L*|lam| *v^(p+1)*Real.exp (-b)*x+200*lam^2*v^(2*p+1)+
      Real.exp (-b)*(25/1000)*T := by
  obtain ⟨h1,h2⟩ := absorption_radius_coefficients hL.le hS8
  have ht := bpPertA_absorption_contraction hS9
  have h1' := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ |lam| *v^(p+1)*Real.exp (-b)*x by positivity)
  have h2' := mul_le_mul_of_nonneg_right h2 (show 0 ≤ lam^2*v^(2*p+1) by positivity)
  have ht' := mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.exp (-b)*T by positivity)
  have he : Real.exp (-b)*Real.exp b = 1 := by rw [← Real.exp_add]; simp
  have heq : (L/4)*Real.exp (-b)*(
      (8+2560000)*A*T*(v*s) +
      (4*A*U*M1 L*v+4200*Real.sqrt L)*|lam| *v^(p+1)*x +
      (800*A*U*v+8*(50+16000000*L*A*U*v)/L)*lam^2*v^(2*p+1)*Real.exp b) =
      ((L/4)*(8+2560000)*A*(v*s))*(Real.exp (-b)*T) +
      (L*A*U*v*M1 L+1050*L*Real.sqrt L)*(|lam| *v^(p+1)*Real.exp (-b)*x) +
      (200*L*A*U*v+2*(50+16000000*L*A*U*v))*(lam^2*v^(2*p+1)) := by
    calc
      _ = ((L/4)*(8+2560000)*A*(v*s))*(Real.exp (-b)*T) +
        (L*A*U*v*M1 L+1050*L*Real.sqrt L)*(|lam| *v^(p+1)*Real.exp (-b)*x) +
        (200*L*A*U*v+2*(50+16000000*L*A*U*v))*(lam^2*v^(2*p+1))*(Real.exp (-b)*Real.exp b) := by
          field_simp
          <;> ring
      _ = _ := by rw [he,mul_one]
  rw [heq] at hD
  nlinarith only [hD,h1',h2',ht']

/-- BP-PERT-a#absorption,: a uniform
pointwise strict contraction forces the actual source excessSup to vanish.
No finiteness or supremum premise is added: the image is bounded directly. -/
theorem excessSup_zero_of_majorant {p : ℕ} {L u0 lam : ℝ}
    {E D R : Set (ℝ × ℝ)} {O0 r0 rl : ℝ × ℝ → ℝ}
    (hR : R.Nonempty) (hT : 0 ≤ excessSup p L u0 lam E D R O0 r0 rl)
    (hbound : ∀ q ∈ R, |partialV D rl q-partialV E r0 q| ≤
      M1 L*|lam| *q.2^(p+1)*Real.exp (-coneB L u0 E O0 r0 (q.1,0))*coneX u0 E O0 r0 q.1 +
      200*lam^2*q.2^(2*p+1)+Real.exp (-coneB L u0 E O0 r0 (q.1,0))*(25/1000)*
        excessSup p L u0 lam E D R O0 r0 rl) :
    excessSup p L u0 lam E D R O0 r0 rl = 0 := by
  apply bpPertA_absorption_sup_zero hT (le_refl (25/1000 : ℝ))
  unfold excessSup
  apply csSup_le (hR.image _)
  rintro z ⟨q,hq,rfl⟩
  have hh := hbound q hq
  have hm : max (|partialV D rl q-partialV E r0 q| -
      M1 L*|lam| *q.2^(p+1)*Real.exp (-coneB L u0 E O0 r0 (q.1,0))*coneX u0 E O0 r0 q.1 -
      200*lam^2*q.2^(2*p+1)) 0 ≤
      Real.exp (-coneB L u0 E O0 r0 (q.1,0))*(25/1000)*excessSup p L u0 lam E D R O0 r0 rl :=
    max_le (by linarith only [hh]) (by positivity)
  have he : Real.exp (coneB L u0 E O0 r0 (q.1,0))*Real.exp (-coneB L u0 E O0 r0 (q.1,0)) = 1 := by
    rw [← Real.exp_add]; simp
  have hi := mul_le_mul_of_nonneg_left hm (Real.exp_pos (coneB L u0 E O0 r0 (q.1,0))).le
  simpa only [excessSup,← mul_assoc,he,one_mul] using hi

end CriticalCollapse.BpChainB
