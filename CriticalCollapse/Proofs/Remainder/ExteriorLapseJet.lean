module

public import CriticalCollapse.Proofs.Remainder.ExteriorJetTransport
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1 (T-omegaV): integrate the actual
frozen lapse-jet difference on the closed common rectangle. The full
source equation, all nonlinear source terms and endpoint regularity
are derived internally. This is an analytic reduction from the indicated
size, first-difference and transformed-edge estimates. -/
theorem extD2_lapse_from_estimates {S D B E β α η Λ a b W ε : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a)
    (hβ : 0 ≤ β-1-η) (hα : α ≤ 2) (hη : 0 ≤ η)
    (hε : ε ∈ Icc 0 1) (hS : 0 ≤ S) (hD : 0 ≤ D) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hsmall : |b|^η ≤ E*ε)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsize : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |partialU (Icc a b ×ˢ Icc 0 W) φE p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) φ p| ≤ S*|p.1|^(-1:ℝ) ∧
      |partialV (Icc a b ×ˢ Icc 0 W) φ p| ≤ S*|p.1|^β)
    (hfirst : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |partialV (Icc a b ×ˢ Icc 0 W) φE p-(1-ε)*partialV (Icc a b ×ˢ Icc 0 W) φ p| ≤
        D*ε*|p.1|^(β-η) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) φE p-(1-ε)*partialU (Icc a b ×ˢ Icc 0 W) φ p| ≤
        D*ε*|p.1|^(1-α-η) ∧
      |ΩE p-Ω p| ≤ D*ε*|p.1|^(β-1-η))
    (hedge : ∀ V ∈ Icc 0 W,
      |partialV (Icc a b ×ˢ Icc 0 W) (fun p => Real.log (ΩE p)) (b,V)-
        partialV (Icc a b ×ˢ Icc 0 W) (fun p => Real.log (Ω p)) (b,V)| ≤ B*|b|^β) :
    let Q := Icc a b ×ˢ Icc 0 W
    ∀ p ∈ Q,
      |partialV Q (fun p => Real.log (ΩE p)) p-
        partialV Q (fun p => Real.log (Ω p)) p| ≤
          (B*E+2*S*D+2*S^2+|Λ| *D/2)*ε*|p.1|^(β-η) := by
  intro Q p hp
  let F : ℝ → ℝ := fun u =>
    partialV Q (fun p => Real.log (ΩE p)) (u,p.2)-
      partialV Q (fun p => Real.log (Ω p)) (u,p.2)
  let dF : ℝ → ℝ := fun u =>
    partialU Q (partialV Q (fun p => Real.log (ΩE p))) (u,p.2)-
      partialU Q (partialV Q (fun p => Real.log (Ω p))) (u,p.2)
  have hLog : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) Q :=
    hs.2.2.1.log (fun z hz => (hs.2.2.2.2.2.1 z hz).ne')
  have hLogE : ContDiffOn ℝ 2 (fun p => Real.log (ΩE p)) Q :=
    he.2.2.1.log (fun z hz => (he.2.2.2.2.2.1 z hz).ne')
  have hReg := Calc.contDiffOn_partialV hs.2.1 hLog
  have hRegE := Calc.contDiffOn_partialV he.2.1 hLogE
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt F (dF u) (Icc a b) u := by
    intro u hu
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hRegE.differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩)).sub
      (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
        (hReg.differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩))
  have hsource : ∀ u ∈ Icc a b,
      |dF u| ≤ (2*S*D+2*S^2+|Λ| *D/2)*ε*|u|^(β-1-η) := by
    intro u hu
    have hu0 : u < 0 := hu.2.trans_lt hb
    have hx : 0 < |u| := abs_pos.mpr hu0.ne
    have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [ha,hu.1]
    have hq : (u,p.2) ∈ Q := ⟨hu,hp.2⟩
    obtain ⟨hue,hug,hv⟩ := hsize (u,p.2) hq
    obtain ⟨hvD,huD,hΩD⟩ := hfirst (u,p.2) hq
    exact exterior_lapse_source_weight hx hx1 hα hη hε hS hD
      hue huD hv hvD hug hΩD (exterior_lapse_difference hs he hq hq)
  have H := exterior_jet_transport hab hb hβ hε.1 hE hB
    (by positivity : 0 ≤ 2*S*D+2*S^2+|Λ| *D/2) hsmall hderiv hsource
    (hedge p.2 hp.2) p.1 hp.1
  convert H using 1 <;> ring

end CriticalCollapse.Remainder
