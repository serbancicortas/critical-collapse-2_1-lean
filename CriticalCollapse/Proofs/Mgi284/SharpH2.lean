module

public import CriticalCollapse.Proofs.Mgi284.SharpCompactSlice
public import CriticalCollapse.Proofs.Mgi284.H2Hardy

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134 and H4MG-CLOSE
L155–156: the two H2 slice bounds extend to the full cone with solution-dependent
sharp constants. The xi bound is derived by the model Hardy inequality on every
full slice. Tail premises are the pointwise-in-time H2a and H2c clauses. -/
theorem mgPsiPrime_sharp_h2_of_slice_inputs {k : ℕ} {Λ R E S : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu₂ : u₂ ∈ Ico 0 a) (hE : 0 < E) (hS : 0 < S)
    (hwr : ∀ t ∈ Ico u₂ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ E ^ 2)
    (hxr : ∀ t ∈ Ico u₂ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2) ≤ S) :
    ∃ Esharp ≥ E, ∃ Ssharp ≥ S, 0 < Esharp ∧ 0 < Ssharp ∧
      ∀ t ∈ Ico 0 a,
        (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), (bondiW D r φ a (uB D r t,y) -
          bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2) ≤ Ssharp := by
  have ha : 0 < a := hu₂.1.trans_lt hu₂.2
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  obtain ⟨Cw,hCw,hBw⟩ := mgPsiPrime_compact_slice_bound hΛ hd hDp hv hu₂ hh.2.1
  obtain ⟨Cx,hCx,hBx⟩ := mgPsiPrime_compact_slice_bound hΛ hd hDp hv hu₂ hh.2.2.2.1
  let Esharp := E + Real.sqrt Cw + 1
  let Ssharp := max S Cx + 1
  have hEe : E ≤ Esharp := by dsimp only [Esharp]; linarith only [Real.sqrt_nonneg Cw]
  have hSs : S ≤ Ssharp := by dsimp only [Ssharp]; linarith only [le_max_left S Cx]
  have hCwe : Cw ≤ Esharp ^ 2 := by
    have hcs : (Real.sqrt Cw) ^ 2 = Cw := Real.sq_sqrt hCw.le
    have hs : 0 ≤ Real.sqrt Cw := Real.sqrt_nonneg Cw
    dsimp only [Esharp]
    nlinarith only [hcs,hs,hE,sq_nonneg E,mul_nonneg hE.le hs]
  have hCxs : Cx ≤ Ssharp := by dsimp only [Ssharp]; linarith only [le_max_right S Cx]
  have hEsq : E ^ 2 ≤ Esharp ^ 2 := pow_le_pow_left₀ hE.le hEe 2
  refine ⟨Esharp,hEe,Ssharp,hSs,hE.trans_le hEe,hS.trans_le hSs,?_⟩
  intro t ht
  have hw : (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ Esharp ^ 2 := by
    by_cases ht₂ : t ≤ u₂
    · exact (hBw t ⟨ht.1,ht₂⟩).trans hCwe
    · exact (hwr t ⟨(lt_of_not_ge ht₂).le,ht.2⟩).trans hEsq
  have hx : (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2) ≤ Ssharp := by
    by_cases ht₂ : t ≤ u₂
    · exact (hBx t ⟨ht.1,ht₂⟩).trans hCxs
    · exact (hxr t ⟨(lt_of_not_ge ht₂).le,ht.2⟩).trans hSs
  have hr : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ht ⟨ht.2.le,le_rfl⟩)).1
  have hhdy := mgH2_hardy_slice hΛ hd ha hDp hv ht (show r (t,a) ∈ Icc 0 (r (t,a)) from ⟨hr,le_rfl⟩)
  exact ⟨hw,hhdy.2.trans hw,hx⟩

end CriticalCollapse.Mgi284
