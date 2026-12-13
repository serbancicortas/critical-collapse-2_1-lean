module

public import CriticalCollapse.Proofs.BpChainB.TermIIIIncomingActual
public import CriticalCollapse.Proofs.BpChainB.TermIIIMajorant

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms (4.3),: complete
integration of the actual four-term a6 estimate, with its source cone
weights, background energy, height powers and rounded constants. This is
an analytic theorem; source predecessor clauses are projected in callers. -/
theorem termIII_bound_of_refined {p : ℕ} (hp : 2 ≤ p)
    {u0 u v L A s lam : ℝ} {b gamma x q : ℝ → ℝ} {H theta : ℝ × ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hbc : ContinuousOn b (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u))
    (hH : ContinuousOn H (Icc u0 u ×ˢ Icc 0 v))
    (ht : ContinuousOn theta (Icc u0 u ×ˢ Icc 0 v))
    (hb0 : ∀ t ∈ Icc u0 u, 0 ≤ b t)
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ (max 1 |u0|)^(1/10 : ℝ))
    (hF1 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, Real.exp (-b t) ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*s^2)
    (hP2 : ∀ t ∈ Icc u0 u, ∀ z ∈ Icc 0 v, lam^2*z^(2*p+1/2 : ℝ) ≤
      Real.exp (-b t)^2*|t| *q t*gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*s)
    (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1)
    (ha6 : ∀ a ∈ Icc u0 u ×ˢ Icc 0 v, Real.exp (-b a.1)*|H a| ≤
      2*M1 L*|lam| *a.2^(p+2)*gamma a.1*Real.exp (-b a.1)^2*x a.1 +
      400*lam^2*a.2^(2*p+2)*gamma a.1*Real.exp (-b a.1) +
      4200*Real.sqrt L*|lam| *a.2^(p+1)*Real.exp (-b a.1)*(|a.1| *gamma a.1)^(3/2 : ℝ) +
      200*lam^2*a.2^(2*p+1)*|a.1| *gamma a.1)
    (henergy : ∀ t ∈ Icc u0 u,
      (∫ z in (0 : ℝ)..v, theta (t,z)^2) ≤ 40000*L*v*|t| *gamma t) :
    (∫ z in (0 : ℝ)..v,
      (∫ t in u0..u, (L/2)*|H (t,z)| *|theta (t,z)| *Real.exp (-b t))^2) ≤
      (21000000000000000*L^3*A^3*|u0|⁻¹*v^(67/20 : ℝ) +
      820000000000*L^2*A^3*|u0| *(max 1 |u0|)^(1/10 : ℝ)*v^(59/20 : ℝ) +
      730000000000000*L^2*A^2*v^(7/5 : ℝ) +
      1640000000000*L*A^2*(max 1 |u0|)^(1/10 : ℝ)*v^(9/10 : ℝ))*
      (lam^2*v^(2*p+3/2 : ℝ)) := by
  let K := Icc u0 u ×ˢ Icc 0 v
  let T : Fin 4 → ℝ × ℝ → ℝ := ![
    (fun a => 2*M1 L*|lam| *a.2^(p+2)*gamma a.1*Real.exp (-b a.1)^2*x a.1),
    (fun a => 400*lam^2*a.2^(2*p+2)*gamma a.1*Real.exp (-b a.1)),
    (fun a => 4200*Real.sqrt L*|lam| *a.2^(p+1)*Real.exp (-b a.1)*(|a.1| *gamma a.1)^(3/2 : ℝ)),
    (fun a => 200*lam^2*a.2^(2*p+1)*|a.1| *gamma a.1)]
  let J : Fin 4 → ℝ := ![
    32768000000*L*A^3/|u0| *lam^2*v^(2*p+4)*s^2,
    1280000*A^3*|u0| *(max 1 |u0|)^(1/10 : ℝ)*lam^2*v^(2*p+7/2 : ℝ),
    1128960000*A^2*lam^2*v^(2*p+2)*s,
    2560000*A^2*(max 1 |u0|)^(1/10 : ℝ)/L*lam^2*v^(2*p+3/2 : ℝ)*s]
  have hbR : ContinuousOn (fun a : ℝ × ℝ => b a.1) K :=
    hbc.comp continuous_fst.continuousOn (fun a ha => ha.1)
  have hgR : ContinuousOn (fun a : ℝ × ℝ => gamma a.1) K :=
    hgc.comp continuous_fst.continuousOn (fun a ha => ha.1)
  have hxR : ContinuousOn (fun a : ℝ × ℝ => x a.1) K :=
    hxc.comp continuous_fst.continuousOn (fun a ha => ha.1)
  have hTR : ∀ i, ContinuousOn (T i) K := by
    intro i
    have hvR : ContinuousOn (fun a : ℝ × ℝ => a.2) K := continuous_snd.continuousOn
    have huR : ContinuousOn (fun a : ℝ × ℝ => |a.1|) K := continuous_fst.continuousOn.abs
    fin_cases i
    · exact ((((hvR.pow (p+2)).const_mul (2*M1 L*|lam|)).mul hgR).mul (hbR.neg.rexp.pow 2)).mul hxR
    · exact (((hvR.pow (2*p+2)).const_mul (400*lam^2)).mul hgR).mul hbR.neg.rexp
    · exact (((hvR.pow (p+1)).const_mul (4200*Real.sqrt L*|lam|)).mul hbR.neg.rexp).mul
        ((huR.mul hgR).rpow_const (by norm_num))
    · exact (((hvR.pow (2*p+1)).const_mul (200*lam^2)).mul huR).mul hgR
  have hJ : ∀ z ∈ Icc 0 v, ∀ i, (∫ t in u0..u, |t|⁻¹*(T i (t,z))^2) ≤ J i := by
    intro z hz
    have hact := termIII_actual_incoming_integrals hu hz.1 hL hA hbc.neg.rexp hgc hxc
      (fun t ht => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb0 t ht))⟩)
      hg hq hF1 hF3 hF7 (fun t ht => hP2 t ht z hz) hF4
    intro i
    fin_cases i
    · exact hact.1.trans (by dsimp [J]; gcongr <;> first | exact hz.1 | exact hz.2)
    · exact hact.2.1.trans (by dsimp [J]; gcongr <;> first | exact hz.1 | exact hz.2)
    · exact hact.2.2.1.trans (by dsimp [J]; gcongr <;> first | exact hz.1 | exact hz.2)
    · exact hact.2.2.2.trans (by dsimp [J]; gcongr <;> first | exact hz.1 | exact hz.2)
  have hsum : ∀ a ∈ K, Real.exp (-b a.1)*|H a| ≤ ∑ i, T i a := by
    intro a ha
    simpa [T,Fin.sum_univ_four] using ha6 a ha
  have hInt := termIII_integrated_components hu hv hL hH ht hTR hbc hgc hsum hJ henergy hF4
  apply termIII_collect hp hL.le (abs_pos.mpr (hu.1.trans_lt hu.2).ne) hA hv hv1 hs hP3
  simpa [J,Fin.sum_univ_four] using hInt

end CriticalCollapse.BpChainB
