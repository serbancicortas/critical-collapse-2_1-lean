module

public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.LocRi191.RegionPast
public import CriticalCollapse.Proofs.Prio9.MixedUniqueness

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Bnc181

/-- Graph node BN-07, centre carrier after pasting:
all clauses of the frozen centre carrier transfer from the actual reference
triangle to the mixed domain. All first derivatives on the union are
proved from the classical regularity, and off-centre positivity is used
only to identify the zero set. This is an analytic pasting helper. -/
theorem bn07_generalCentreData {Λ c δ η0 : ℝ} (hδ : 0 < δ) (hδη : δ ≤ η0)
    {a : ℝ → ℝ} {W R F WS rS φS : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain (c-δ) c (c+δ)) W R F)
    (hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0)) WS rS φS)
    (hdS : HasCenterData (centreTriangle (c-η0) (c+η0)) a WS rS φS)
    (he : EqOn W WS (centreTriangle (c-δ) c) ∧
      EqOn R rS (centreTriangle (c-δ) c) ∧ EqOn F φS (centreTriangle (c-δ) c))
    (hpos : ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1 < p.2 → 0 < R p) :
    HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W R F := by
  let K := bnc04Domain (c-δ) c (c+δ)
  let T := centreTriangle (c-δ) c
  have hT := uniqueDiffOn_centreTriangle (by linarith : c-δ < c)
  have tK : T ⊆ K := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,by linarith [hp.2.2]⟩
  have tS : T ⊆ centreTriangle (c-η0) (c+η0) := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,by linarith [hp.2.2]⟩
  have data := LocRi191.hasCenterData_restrict (GtMisc.gt19_solution_two hsS) hdS tS hT
  have cen (p : ℝ × ℝ) (hp : p ∈ K) (heq : p.1 = p.2) : p ∈ T := by
    exact ⟨hp.1,hp.2.2.1,by linarith [hp.2.1]⟩
  have zero (p : ℝ × ℝ) (hp : p ∈ K) (heq : p.1 = p.2) : R p=0 := by
    have ht := cen p hp heq
    exact (he.2.1 ht).trans (((data.1 p ht).2).2 heq)
  refine ⟨?_,?_⟩
  · intro p hp
    by_cases heq : p.1 = p.2
    · exact ⟨(zero p hp heq).ge,⟨fun _ => heq,fun _ => zero p hp heq⟩⟩
    · have hr : 0 < R p := hpos p hp (lt_of_le_of_ne hp.2.2.1 heq)
      exact ⟨hr.le,⟨fun hz => (hr.ne' hz).elim,fun hz => (heq hz).elim⟩⟩
  · intro p hp heq
    have ht := cen p hp heq
    have d := data.2 p ht heq
    have u {f g : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 1 f K) (eq : EqOn f g T) :
        partialU K f p=partialU T g p := by
      rw [← Model2.partialU_subset tK hT ht (cf.differentiableOn one_ne_zero p hp)]
      exact DoubleNull.partialU_congr eq ht
    have v {f g : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 1 f K) (eq : EqOn f g T) :
        partialV K f p=partialV T g p := by
      rw [← Model2.partialV_subset tK hT ht (cf.differentiableOn one_ne_zero p hp)]
      exact DoubleNull.partialV_congr eq ht
    exact ⟨(v (hs.2.2.2.1.of_le (by norm_num)) he.2.1).trans d.1,
      (he.2.2 ht).trans d.2.1,
      (u (hs.2.2.2.2.1.of_le (by norm_num)) he.2.2).trans d.2.2.1,
      (v (hs.2.2.2.2.1.of_le (by norm_num)) he.2.2).trans d.2.2.2.1,
      (he.1 ht).trans d.2.2.2.2.1,
      (u (hs.2.2.1.of_le (by norm_num)) he.1).trans d.2.2.2.2.2.1,
      (v (hs.2.2.1.of_le (by norm_num)) he.1).trans d.2.2.2.2.2.2⟩

end CriticalCollapse.Prio9
