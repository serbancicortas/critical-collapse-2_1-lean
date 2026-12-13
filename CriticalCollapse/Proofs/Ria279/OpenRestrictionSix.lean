module

public import CriticalCollapse.Proofs.Ria279.C3PhiRectangleSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull

/-- Graph node RIB-C3PHI, off-centre localization (RI-GAPS-B L306–308):
restricting D by an open set preserves the actual first partials there,
without any additional differentiability hypothesis. -/
theorem partials_inter_open6 {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {p : ℝ × ℝ} (hp : p ∈ O) (f : ℝ × ℝ → ℝ) :
    partialU (D ∩ O) f p = partialU D f p ∧
      partialV (D ∩ O) f p = partialV D f p := by
  have hh := fderivWithin_inter (𝕜 := ℝ) (f := f) (s := D) (hO.mem_nhds hp)
  exact ⟨congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hh,
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hh⟩

/-- Graph node RIB-C3PHI, off-centre localization (RI-GAPS-B L306–308):
all iterated outgoing within-domain derivatives agree after restriction
by an open set, at its points. -/
theorem iteratedV_inter_open6 {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (f : ℝ × ℝ → ℝ) (j : ℕ) :
    EqOn ((partialV (D ∩ O))^[j] f) ((partialV D)^[j] f) (D ∩ O) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j hj =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    rw [partialV_congr hj hp,(partials_inter_open6 hO hp.2 _).2]

/-- Graph node RIB-C3PHI, off-centre localization (RI-GAPS-B L306–308):
the closure-of-interior property persists under restriction by an open set. -/
theorem closureInterior_inter_open6 {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) :
    ∀ q ∈ D ∩ O, q ∈ closure (interior (D ∩ O)) := by
  intro q hq
  rw [interior_inter,hO.interior_eq]
  exact hO.closure_inter ⟨hcl q hq.1,hq.2⟩

end CriticalCollapse.Ria279
