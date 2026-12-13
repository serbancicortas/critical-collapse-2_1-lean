module

public import CriticalCollapse.Proofs.RiiEps.FirstOrderSourceChain
public import CriticalCollapse.Proofs.RiiEps.SecondScalarStep

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, through G3 (STRIP2-CLOSE sections 4.2--4.4):
one uniform source chain proves both first scalar rows, first lapse, G2
and G3 from primitive geometry and actual outgoing/incoming data. The
standing data coefficients A,B,K precede the common cone threshold and
coefficient. No interior derivative estimate or transport is assumed.
This is an analytic chain; full source/domain adapters remain separate. -/
theorem second_order_source_chain (a n A B K L : ℝ)
    (ha : 0 ≤ a) (hn : 3 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        |p.1|/4 ≤ r p ∧ |r p| ≤ B*|p.1| ∧
        |partialV (strip (-Umax) (-T) (-W)) r p| ≤ B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B ∧ Omega2 p ≤ B*|p.1|^a) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^(n-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^(n-1-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
          A*(T^(2*a+2)+t^(n-2)*T^(-(1/2) : ℝ))) →
      ∀ p ∈ strip (-Umax) (-T) (-W),
        |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q)) p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r) p| ≤
          C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) p| ≤
          C*(|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1/2) : ℝ)) := by
  obtain ⟨U0,hU0,hU01,S,hS,hfirst⟩ :=
    first_order_source_chain a n A B K L ha (by linarith) hA hB hK
  let E := 1+A+B+S
  let Q := 2*(E^2*(7+2*K^2)+4*E^3*(12+2*K+K^2+K^3))
  let C := E+Q
  have hE1 : 1 ≤ E := by dsimp [E]; linarith
  have hE : 0 ≤ E := by linarith
  have hAE : A ≤ E := by dsimp [E]; linarith
  have hBE : B ≤ E := by dsimp [E]; linarith
  have hSE : S ≤ E := by dsimp [E]; linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hEC : E ≤ C := by dsimp [C]; linarith
  have hQC : Q ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := by dsimp [C]; linarith
  have scale {x z c d : ℝ} (hx : |x| ≤ c*z) (hz : 0 ≤ z) (hcd : c ≤ d) : |x| ≤ d*z :=
    hx.trans (mul_le_mul_of_nonneg_right hcd hz)
  refine ⟨U0,hU0,hU01,C,hC,?_⟩
  intro T Umax W hT hTU hUU hW hW1 hwidth Omega2 r phi hsol hgeom hDT hN hDTL hDT2
  let D := strip (-Umax) (-T) (-W)
  have hsol2 : IsDoubleNullSolution 2 L D Omega2 r phi :=
    ⟨by norm_num,hsol.2.1,hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.2⟩
  have hfirst' := hfirst T Umax W hT hTU hUU hW hW1 hwidth Omega2 r phi hsol2 hgeom hDT hN hDTL
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| :=
    abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  have hP (p : ℝ × ℝ) : 0 ≤ |p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ) := by positivity
  have hR (p : ℝ × ℝ) :
      0 ≤ |p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2) := by positivity
  have hsecond : ∀ p ∈ D,
      |partialV D (partialV D phi) p| ≤ Q*(|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1/2) : ℝ)) := by
    apply second_scalar_from_solution hT hTU (hUU.trans hU01) hW hW1 ha hn hE1 hK hwidth hsol
    · intro p hp
      have hg := hgeom p hp
      have hf := hfirst' p hp
      refine ⟨hg.1,(le_abs_self (r p)).trans (scale hg.2.1 (abs_nonneg _) hBE),
        hg.2.2.2.1.trans hBE,scale hg.2.2.1 (by positivity) hBE,
        scale hf.2.1 (by positivity) hSE,scale hf.1 (hP p) hSE,scale hf.2.2.2 (hR p) hSE⟩
    · intro t ht
      exact scale (hDT2 t ht)
        (add_nonneg (Real.rpow_nonneg hT.le _)
          (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg hT.le _))) hAE
  intro p hp
  have hf := hfirst' p hp
  refine ⟨scale hf.1 (hP p) (hSE.trans hEC),scale hf.2.1 (by positivity) (hSE.trans hEC),
    scale hf.2.2.1 (by positivity) (hSE.trans hEC),scale hf.2.2.2 (hR p) (hSE.trans hEC),
    scale (hsecond p hp) (by positivity) hQC⟩

end CriticalCollapse.RiiEps
