module

public import CriticalCollapse.Proofs.CtxHol.Contract
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b
open scoped ENNReal

/-- Graph node CTX-HOL: a derivative-family sup
bound bounds every individual word, with no change of constant. -/
theorem ctxHol_abs_word_le {j : ℕ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hb : derivativeSup j D f ≤ ENNReal.ofReal k)
    (d : Fin j → Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    |((List.ofFn d).foldr (fun b g => pd D b g) f) p| ≤ k := by
  have h : ENNReal.ofReal |((List.ofFn d).foldr (fun b g => pd D b g) f) p| ≤
      ENNReal.ofReal k := (le_iSup_of_le d le_rfl).trans ((le_iSup₂_of_le p hp le_rfl).trans hb)
  exact (ENNReal.ofReal_le_ofReal_iff hk).mp h

/-- Graph node CTX-HOL: the source first-order
bounds in `(rho,t)` imply the null-coordinate first-order bounds with the same constant. -/
theorem ctxHol_null_first_le {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f Q) {k : ℝ} (hk : 0 ≤ k)
    (hb : derivativeSup 1 (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal k)
    {p : ℝ × ℝ} (hp : p ∈ Q) : |partialU Q f p| ≤ k ∧ |partialV Q f p| ≤ k := by
  let q := rhoTMap p
  have hq : q ∈ rhoTDomain Q := by
    change rhoTInv (rhoTMap p) ∈ Q
    rwa [rhoTInv_rhoTMap]
  have hU := ctxHol_abs_word_le hk hb (fun _ => true) hq
  have hV := ctxHol_abs_word_le hk hb (fun _ => false) hq
  have heU := partialU_pullbackRhoT (uniqueDiffOn_rhoTDomain hQ q hq) (hf _ hq)
  have heV := partialV_pullbackRhoT (uniqueDiffOn_rhoTDomain hQ q hq) (hf _ hq)
  simp [List.ofFn_succ, pd] at hU hV
  rw [heU] at hU
  rw [heV] at hV
  simp only [q, rhoTInv_rhoTMap] at hU hV
  rcases abs_le.mp hU with ⟨hU1,hU2⟩
  rcases abs_le.mp hV with ⟨hV1,hV2⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Graph node CTX-HOL: the mixed `(rho,t)`
second derivative as a null-coordinate expression, including the boundary. -/
theorem ctxHol_rho_t_mixed {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Q) {q : ℝ × ℝ} (hq : q ∈ rhoTDomain Q) :
    partialU (rhoTDomain Q) (partialV (rhoTDomain Q) (pullbackRhoT f)) q =
      partialV Q (partialU Q f) (rhoTInv q) + partialV Q (partialV Q f) (rhoTInv q) -
        (partialU Q (partialU Q f) (rhoTInv q) + partialU Q (partialV Q f) (rhoTInv q)) := by
  have hE := uniqueDiffOn_rhoTDomain hQ
  have hdU := DoubleNull.differentiableWithinAt_partialU hf hQ hq
  have hdV := DoubleNull.differentiableWithinAt_partialV hf hQ hq
  rw [DoubleNull.partialU_congr
    (eqOn_partialV_pullbackRhoT hQ (hf.differentiableOn (by norm_num))) hq]
  have hdg : DifferentiableWithinAt ℝ (fun p => partialU Q f p + partialV Q f p) Q (rhoTInv q) := hdU.add hdV
  rw [partialU_pullbackRhoT (hE q hq) hdg,
    DoubleNull.partialV_add (hQ _ hq) hdU hdV, DoubleNull.partialU_add (hQ _ hq) hdU hdV]

/-- Graph node CTX-HOL: the source second-order
bounds in `(rho,t)` imply bounds for every null-coordinate second derivative.
This closes the coordinate convention in the low-order scalar coefficient estimates. -/
theorem ctxHol_null_second_le {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (hint : Q ⊆ closure (interior Q)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Q)
    {k : ℝ} (hk : 0 ≤ k)
    (hb : derivativeSup 2 (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal k)
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    |partialU Q (partialU Q f) p| ≤ k ∧ |partialU Q (partialV Q f) p| ≤ k ∧
      |partialV Q (partialU Q f) p| ≤ k ∧ |partialV Q (partialV Q f) p| ≤ k := by
  let q := rhoTMap p
  have hq : q ∈ rhoTDomain Q := by
    change rhoTInv (rhoTMap p) ∈ Q
    rwa [rhoTInv_rhoTMap]
  have hUU := ctxHol_abs_word_le hk hb ![true,true] hq
  have hVV := ctxHol_abs_word_le hk hb ![false,false] hq
  have hUV := ctxHol_abs_word_le hk hb ![true,false] hq
  simp [List.ofFn_succ, pd] at hUU hVV hUV
  rw [partialU_partialU_pullbackRhoT hQ hf hq] at hUU
  rw [partialV_partialV_pullbackRhoT hQ hf hq] at hVV
  rw [ctxHol_rho_t_mixed hQ hf hq] at hUV
  have hc := (DoubleNull.partialU_partialV_comm hf hQ hp (hint hp)).symm
  simp only [q,rhoTInv_rhoTMap] at hUU hVV hUV
  rw [hc] at hUU hVV hUV
  rcases abs_le.mp hUU with ⟨h11,h12⟩
  rcases abs_le.mp hVV with ⟨h21,h22⟩
  rcases abs_le.mp hUV with ⟨h31,h32⟩
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩,
    ?_, abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [hc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Graph node CTX-HOL: a nondegenerate closed
characteristic rectangle is accumulated by its interior, including its four edges. -/
theorem ctxHol_rectangle_closure_interior {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) :
    Icc u₀ u₁ ×ˢ Icc v₀ v₁ ⊆ closure (interior (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) := by
  have hcv : Convex ℝ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hne : (interior (Icc u₀ u₁ ×ˢ Icc v₀ v₁)).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv)
  rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

end CriticalCollapse.CtxHol
