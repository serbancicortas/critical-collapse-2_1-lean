module

public import CriticalCollapse.Proofs.Remainder.ExteriorJetTransport
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Calc.Schwarz

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §§3.2,3.4: integrate a mixed source
on the actual closed rectangle, with separate data on its two edges.
The full positive power is retained before adding the incoming data.
All derivatives are within the closed rectangle. -/
theorem exterior_rectangle_transport {a b W A η ε E B C B0 : ℝ}
    (hab : a < b) (hb : b < 0) (hW : W ∈ Ioc (0:ℝ) 1)
    (hA : 0 ≤ A-1-η) (hε : 0 ≤ ε) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b ×ˢ Icc 0 W))
    (hsmall : |b|^η ≤ E*ε)
    (hsource : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |partialU (Icc a b ×ˢ Icc 0 W) (partialV (Icc a b ×ˢ Icc 0 W) f) p| ≤
        C*ε*|p.1|^(A-1-η))
    (hedge : ∀ V ∈ Icc 0 W, |f (b,V)-f (b,0)| ≤ B*|b|^A)
    (hzero : ∀ u ∈ Icc a b, |f (u,0)| ≤ B0*ε*|u|^(-η)) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |f p| ≤ B0*ε*|p.1|^(-η)+(B*E+C)*ε*|p.1|^(A-η) := by
  let Q := Icc a b ×ˢ Icc 0 W
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hcl : Q ⊆ closure (interior Q) := by
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hab.ne,
      closure_interior_Icc hW.1.ne]
  have huReg := Calc.contDiffOn_partialU hQ hf
  intro p hp
  let F : ℝ → ℝ := fun u => f (u,p.2)-f (u,0)
  let dF : ℝ → ℝ := fun u => partialU Q f (u,p.2)-partialU Q f (u,0)
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt F (dF u) (Icc a b) u := by
    intro u hu
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hf.differentiableOn (by norm_num) (u,p.2) ⟨hu,hp.2⟩)).sub
      (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
        (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.1.le⟩)
        (hf.differentiableOn (by norm_num) (u,0) ⟨hu,le_rfl,hW.1.le⟩))
  have hs : ∀ u ∈ Icc a b, |dF u| ≤ C*ε*|u|^(A-1-η) := by
    intro u hu
    have hdV : ∀ v ∈ Icc 0 W, HasDerivWithinAt (fun v => partialU Q f (u,v))
        (partialU Q (partialV Q f) (u,v)) (Icc 0 W) v := by
      intro v hv
      have H := Calc.hasDerivWithinAt_slice_partialV (p := (u,v)) hu
        (huReg.differentiableOn one_ne_zero (u,v) ⟨hu,hv⟩)
      rwa [← DoubleNull.partialU_partialV_comm hf hQ ⟨hu,hv⟩ (hcl ⟨hu,hv⟩)] at H
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hdV
      (fun v hv => by
        simpa only [Real.norm_eq_abs] using hsource (u,v) ⟨hu,Ico_subset_Icc_self hv⟩) p.2 hp.2
    simp only [Real.norm_eq_abs,sub_zero] at H
    exact H.trans (by
      have hn : 0 ≤ C*ε*|u|^(A-1-η) := by positivity
      nlinarith only [hp.2.2.trans hW.2,hn])
  have H := exterior_jet_transport hab hb hA hε hE hB hC hsmall hd hs
    (hedge p.2 hp.2) p.1 hp.1
  have ht := abs_add_le (f (p.1,p.2)-f (p.1,0)) (f (p.1,0))
  rw [sub_add_cancel,Prod.eta] at ht
  exact ht.trans (by dsimp [F] at H; linarith only [H,hzero p.1 hp.1])

/-- EXT-BOOT, EXTE-CLOSE §§3.3–3.4: extracting the common
small cone power retains the epsilon and loss weights exactly. -/
theorem exterior_cone_power {a u A s η : ℝ} (hu : a ≤ u) (hu0 : u < 0)
    (ha : -1 ≤ a) (hs : 0 ≤ s) (hAs : s ≤ A) :
    |u|^(A-η) ≤ |a|^s*|u|^(-η) := by
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hxa : |u| ≤ |a| := by
    rw [abs_of_neg hu0,abs_of_neg (hu.trans_lt hu0)]
    linarith only [hu]
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [ha,hu]
  have H : |u|^A ≤ |a|^s :=
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 hAs).trans
      (Real.rpow_le_rpow (abs_nonneg _) hxa hs)
  rw [show A-η = A+(-η) by ring,Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.Remainder
