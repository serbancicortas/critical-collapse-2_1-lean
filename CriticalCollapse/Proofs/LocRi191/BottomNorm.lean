module

public import CriticalCollapse.Proofs.LocRi191.TraceNorm
public import CriticalCollapse.Proofs.LocRi191.StripWidth

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set

/-- Graph node GT-23#stepping-bootstrap:
compact classical bottom data have a common C¹ bound on every nondegenerate
subinterval. All derivatives are within the respective closed intervals. -/
theorem gt23_bottom_subinterval_control {u₁ u₂ : ℝ} {B : ℝ → ℝ × ℝ × ℝ}
    (hu : u₁ < u₂) (hB : ContDiffOn ℝ 1 B (Icc u₁ u₂)) :
    ∃ C > 0, ∀ a b : ℝ, u₁ ≤ a → a < b → b ≤ u₂ →
      ∀ u ∈ Icc a b, ‖B u‖ ≤ C ∧ ‖derivWithin B (Icc a b) u‖ ≤ C := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuousOn_derivWithin (uniqueDiffOn_Icc hu) le_rfl)
  refine ⟨max A E + 1,?_,?_⟩
  · have hn := hA u₁ (left_mem_Icc.mpr hu.le)
    have : 0 ≤ A := (norm_nonneg _).trans hn
    linarith [le_max_left A E]
  · intro a b ha hab hb u huI
    have hsub : Icc a b ⊆ Icc u₁ u₂ := Icc_subset_Icc ha hb
    have hd : derivWithin B (Icc a b) u = derivWithin B (Icc u₁ u₂) u :=
      derivWithin_subset hsub (uniqueDiffOn_Icc hab u huI)
        (hB.differentiableOn (by norm_num) u (hsub huI))
    exact ⟨(hA u (hsub huI)).trans (by linarith [le_max_left A E]),
      hd ▸ (hE u (hsub huI)).trans (by linarith [le_max_right A E])⟩

/-- Graph node GT-23#stepping-bootstrap:
the prescribed bottom trace of the original development has a numerical
C¹ control chosen before the stepping time or a candidate solution. -/
theorem gt23_original_bottom_trace_control {k : ℕ} {Λ rIn u₁ u₂ v₁ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hu : u₁ < u₂)
    (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D) :
    ∃ C > 0, ∀ a b : ℝ, u₁ ≤ a → a < b → b ≤ u₂ →
      ∀ u ∈ Icc a b, ‖(r (u,v₁),Real.log (Ω (u,v₁)),φ (u,v₁))‖ ≤ C ∧
        ‖derivWithin (fun t => (r (t,v₁),Real.log (Ω (t,v₁)),φ (t,v₁)))
          (Icc a b) u‖ ≤ C := by
  have hs := hdev.2.2.2.2.2.1
  have hk : (1 : WithTop ℕ∞) ≤ k := by
    exact_mod_cast (show 1 ≤ k by have := hs.1; omega)
  have hkr : (1 : WithTop ℕ∞) ≤ (k+1:ℕ) := by
    exact_mod_cast (show 1 ≤ k+1 by omega)
  have hr : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le hkr
  have hω : ContDiffOn ℝ 1 (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.of_le hk).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hφ : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le hk
  exact gt23_bottom_subinterval_control hu
    ((hr.prodMk (hω.prodMk hφ)).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u huI => hB ⟨huI,rfl⟩))

/-- Graph node GT-23#stepping-bootstrap:
one numerical constant bounds GT-11's actual edge-data norm for every
proposed next strip. It is chosen before the stepped solution and its edges. -/
theorem gt23_stepping_dataNorm_control {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    ∃ C > 0, ∀ s : ℝ, u₁ < s → s ≤ u₂ →
    ∀ X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ,
    ∀ a ∈ Icc u₁ s, ∀ b : ℝ, a < b → b ≤ u₂ →
      Gt10Fix169.gt10DataNorm a b v₁ v₂
        (fun t => (r (t,v₁),Real.log (Ω (t,v₁)),φ (t,v₁)))
        (fun t => (X.radius (a,t),Real.log (X.lapse (a,t)),X.scalar (a,t))) ≤ C := by
  obtain ⟨CB,hCB,hbottom⟩ := gt23_original_bottom_trace_control hmax.1 hu hB
  obtain ⟨CL,hCL,hleft⟩ := gt23_stepping_outgoing_trace_control hmax hΛ hu hv hRT hL hB hgap
  refine ⟨max CB CL,lt_max_of_lt_left hCB,?_⟩
  intro s hus hsu X a ha b hab hb
  have hBB := hbottom a b ha.1 hab hb
  have hLL := hleft s hus hsu X a ha
  apply gt23_dataNorm_upper
  · simpa only [uIcc_of_le hab.le] using
      (fun t ht => (hBB t ht).1.trans (le_max_left CB CL))
  · simpa only [uIcc_of_le hab.le] using
      (fun t ht => (hBB t ht).2.trans (le_max_left CB CL))
  · simpa only [uIcc_of_le hv.le] using
      (fun t ht => (hLL t ht).1.trans (le_max_right CB CL))
  · simpa only [uIcc_of_le hv.le] using
      (fun t ht => (hLL t ht).2.trans (le_max_right CB CL))

end CriticalCollapse.LocRi191
