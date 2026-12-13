module

public import CriticalCollapse.Proofs.Rho254.Refl
public import Mathlib.Topology.Piecewise

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Rho254

/-- The reflected affine argument in EXT_3,. -/
noncomputable def reflectionPoint (ρ : ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  ρ - ext3Lam j * (x-ρ)

/-- Graph node C3-CT-MAIN#rho-extension: every reflected
argument lies in the old interval on the extended right half. -/
theorem reflectionPoint_mem {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Icc ρ (2*ρ)) (j : Fin 4) :
    reflectionPoint ρ j x ∈ Icc 0 ρ := by
  obtain ⟨hl,hu⟩ := ext3Lam_mem j
  have hs0 : 0 ≤ x-ρ := sub_nonneg.mpr hx.1
  have hs1 : x-ρ ≤ ρ := by linarith [hx.2]
  have hb : ext3Lam j * (x-ρ) ≤ ρ / 2 := by nlinarith
  dsimp [reflectionPoint]
  constructor <;> nlinarith [mul_nonneg hl.le hs0]

/-- Graph node C3-CT-MAIN#rho-extension: the right
formula includes the joining point because the coefficients sum to one. -/
theorem reflExt_eqOn_right {ρ : ℝ} {d : Fin 4 → ℝ} {q : ℝ → ℝ}
    (hd : ∑ j, d j = 1) :
    EqOn (reflExt ρ d q) (fun x => ∑ j, d j * q (reflectionPoint ρ j x)) (Ici ρ) := by
  intro x hx
  by_cases he : x = ρ
  · subst x
    simp [reflExt,reflectionPoint,← Finset.sum_mul,hd]
  · have hlt : ¬ x ≤ ρ := by
      intro hh
      exact he (le_antisymm hh hx)
    simp only [reflExt,hlt,↓reduceIte,reflectionPoint]

/-- Graph node C3-CT-MAIN#rho-extension: the reflected
extension of a continuous function is continuous, including the join. -/
theorem reflExt_continuousOn {ρ : ℝ} {d : Fin 4 → ℝ} {q : ℝ → ℝ}
    (hρ : 0 < ρ) (hd : ∑ j, d j = 1) (hq : ContinuousOn q (Icc 0 ρ)) :
    ContinuousOn (reflExt ρ d q) (Icc 0 (2*ρ)) := by
  have hleft : ContinuousOn (reflExt ρ d q) (Icc 0 ρ) :=
    hq.congr (fun x hx => reflExt_of_le hx.2)
  have hright : ContinuousOn (reflExt ρ d q) (Icc ρ (2*ρ)) := by
    apply ContinuousOn.congr (f := fun x => ∑ j, d j * q (reflectionPoint ρ j x))
    · apply continuousOn_finsetSum
      intro j _
      exact (hq.comp (by unfold reflectionPoint; fun_prop) (fun x hx => reflectionPoint_mem hρ hx j)).const_mul (d j)
    · intro x hx
      exact reflExt_eqOn_right hd hx.1
  have hunion : Icc (0:ℝ) ρ ∪ Icc ρ (2*ρ) = Icc 0 (2*ρ) := by
    ext x
    simp only [mem_union,mem_Icc]
    constructor
    · rintro (h|h) <;> constructor <;> linarith [h.1,h.2]
    · intro h; rcases le_total x ρ with hh|hh
      · exact Or.inl ⟨h.1,hh⟩
      · exact Or.inr ⟨hh,h.2⟩
  rw [← hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- Graph node C3-CT-MAIN#rho-extension: differentiating
one reflection multiplies its coefficients by -lambda, with within-domain derivatives
and both one-sided derivatives glued at the old endpoint. -/
theorem reflExt_hasDerivWithinAt {ρ x : ℝ} {d e : Fin 4 → ℝ} {q q1 : ℝ → ℝ}
    (hρ : 0 < ρ) (hd : ∑ j, d j = 1) (he : ∑ j, e j = 1)
    (hde : ∀ j, e j = d j * (-ext3Lam j))
    (hq : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt q (q1 t) (Icc 0 ρ) t)
    (_hx : x ∈ Icc 0 (2*ρ)) :
    HasDerivWithinAt (reflExt ρ d q) (reflExt ρ e q1 x) (Icc 0 (2*ρ)) x := by
  have hleft : HasDerivWithinAt (reflExt ρ d q) (reflExt ρ e q1 x) (Icc 0 ρ) x := by
    by_cases hm : x ∈ Icc 0 ρ
    · rw [reflExt_of_le hm.2]
      exact (hq x hm).congr (fun t ht => reflExt_of_le ht.2) (reflExt_of_le hm.2)
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hm)
  have hright : HasDerivWithinAt (reflExt ρ d q) (reflExt ρ e q1 x) (Icc ρ (2*ρ)) x := by
    by_cases hm : x ∈ Icc ρ (2*ρ)
    · have hs : HasDerivWithinAt (fun t => ∑ j, d j * q (reflectionPoint ρ j t))
          (∑ j, e j * q1 (reflectionPoint ρ j x)) (Icc ρ (2*ρ)) x := by
        convert HasDerivWithinAt.sum (u := Finset.univ) (fun j _ =>
          ((hq (reflectionPoint ρ j x) (reflectionPoint_mem hρ hm j)).comp x
            (((hasDerivAt_id x).sub_const ρ).const_mul (ext3Lam j) |>.const_sub ρ
              |>.hasDerivWithinAt) (fun t ht => reflectionPoint_mem hρ ht j)).const_mul (d j)) using 1
        · rfl
        · apply Finset.sum_congr rfl
          intro j _
          rw [hde j]
          ring
      rw [reflExt_eqOn_right he hm.1]
      exact hs.congr (fun t ht => reflExt_eqOn_right hd ht.1) (reflExt_eqOn_right hd hm.1)
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [isClosed_Icc.closure_eq] using hm)
  have hu := hleft.union hright
  apply hu.mono
  intro t ht
  rcases le_total t ρ with hh|hh
  · exact Or.inl ⟨ht.1,hh⟩
  · exact Or.inr ⟨hh,ht.2⟩

end CriticalCollapse.Rho260
