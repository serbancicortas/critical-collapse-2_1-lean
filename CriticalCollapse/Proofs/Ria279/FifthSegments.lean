module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt Rij276

/-- Graph node C2PHI-E, Step 2.4c (C2PHI-I L244–250): both actual
first weighted derivatives are continuous up to their centre endpoints
and vanish there. This uses only within-domain C2 regularity and a
linear radius domination of the scalar, supplied by E2a on a compact
triangle. No smooth extension of sqrt(r) across Gamma is introduced. -/
theorem c2phiE_weightedSegments {D : Set (ℝ × ℝ)} {u v A B : ℝ}
    {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr0 : ∀ q ∈ centreTriangle u v, 0 ≤ r q)
    (hfbd : ∀ q ∈ centreTriangle u v, |f q| ≤ A*r q)
    (hru : ∀ q ∈ centreTriangle u v, |partialU D r q| ≤ B)
    (hrv : ∀ q ∈ centreTriangle u v, |partialV D r q| ≤ B)
    (hcu : r (u,u) = 0) (hcv : r (v,v) = 0) (huv : u ≤ v) :
    let w := fun q => Real.sqrt (r q)*f q
    ContinuousOn (fun s => partialV D w (s,v)) (Icc u v) ∧
    ContinuousOn (fun t => partialU D w (u,t)) (Icc u v) ∧
    partialV D w (v,v) = 0 ∧ partialU D w (u,u) = 0 := by
  intro w
  have hsegU (s : ℝ) (hs : s ∈ Icc u v) : (s,v) ∈ centreTriangle u v := ⟨hs.1,hs.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ centreTriangle u v := ⟨le_rfl,ht.1,ht.2⟩
  have hz (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) : r q = 0 → f q = 0 := by
    intro he
    have hh := hfbd q hq
    rw [he,mul_zero] at hh
    exact abs_nonpos_iff.mp hh
  have hU (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :=
    sqrtProduct_partialU hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) (hsub hq) (hz q hq)
  have hV (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :=
    sqrtProduct_partialV hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num)) (hsub hq) (hz q hq)
  have hrc := hr.continuousOn
  have hfc := hf.continuousOn
  have hruc := (contDiffOn_partialU (n := 1) hr hD).continuousOn
  have hrvc := (contDiffOn_partialV (n := 1) hr hD).continuousOn
  have hfuc := (contDiffOn_partialU (n := 1) hf hD).continuousOn
  have hfvc := (contDiffOn_partialV (n := 1) hf hD).continuousOn
  have hcV := sqrtProduct_expr_continuousOn (hrc.comp (by fun_prop) (fun s hs => hsub (hsegU s hs)))
    (hfc.comp (by fun_prop) (fun s hs => hsub (hsegU s hs)))
    (hrvc.comp (by fun_prop) (fun s hs => hsub (hsegU s hs)))
    (hfvc.comp (by fun_prop) (fun s hs => hsub (hsegU s hs))) hA hB
    (fun s hs => hr0 _ (hsegU s hs)) (fun s hs => hfbd _ (hsegU s hs))
    (fun s hs => hrv _ (hsegU s hs))
  have hcU := sqrtProduct_expr_continuousOn (hrc.comp (by fun_prop) (fun t ht => hsub (hsegV t ht)))
    (hfc.comp (by fun_prop) (fun t ht => hsub (hsegV t ht)))
    (hruc.comp (by fun_prop) (fun t ht => hsub (hsegV t ht)))
    (hfuc.comp (by fun_prop) (fun t ht => hsub (hsegV t ht))) hA hB
    (fun t ht => hr0 _ (hsegV t ht)) (fun t ht => hfbd _ (hsegV t ht))
    (fun t ht => hru _ (hsegV t ht))
  refine ⟨hcV.congr (fun s hs => hV (s,v) (hsegU s hs)),
    hcU.congr (fun t ht => hU (u,t) (hsegV t ht)),?_,?_⟩
  · rw [show partialV D w (v,v) = _ from hV (v,v) (hsegU v ⟨huv,le_rfl⟩)]
    simp only [hcv,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero]
  · rw [show partialU D w (u,u) = _ from hU (u,u) (hsegV u ⟨le_rfl,huv⟩)]
    simp only [hcu,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero]

end CriticalCollapse.Ria279
