module

public import CriticalCollapse.Proofs.GtChain176.ThinStrip
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set GtCore148

/-- Graph node GT-23#stepping-bootstrap:
the characteristic traces of a frozen classical rectangle solution have
exactly GT-11's source data regularity and tangential Ray constraints.
The triple is the source (r,log Omega²,phi), with derivatives within the edges. -/
theorem gt23_rectangle_edgeData {k : ℕ} {Λ u₀ u₁ v₀ v₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hs : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ) :
    let Y := fun p => (r p,Real.log (Ω p),φ p)
    ContDiffOn ℝ k (fun u => Y (u,v₀)) (uIcc u₀ u₁) ∧
    ContDiffOn ℝ k (fun v => Y (u₀,v)) (uIcc v₀ v₁) ∧
    ContDiffOn ℝ (k+1:ℕ) (fun u => r (u,v₀)) (uIcc u₀ u₁) ∧
    ContDiffOn ℝ (k+1:ℕ) (fun v => r (u₀,v)) (uIcc v₀ v₁) ∧
    (∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) (fun s => Y (s,v₀)) u = 0) ∧
    (∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) (fun s => Y (u₀,s)) v = 0) := by
  intro Y
  let R := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hrk : ContDiffOn ℝ k r R := hs.2.2.2.1.of_le (by
    exact_mod_cast (Nat.le_succ k))
  have hωk : ContDiffOn ℝ k (fun p => Real.log (Ω p)) R :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hYk : ContDiffOn ℝ k Y R := hrk.prodMk (hωk.prodMk hs.2.2.2.2.1)
  have hY2 : ContDiffOn ℝ 2 Y R := hYk.of_le hk2
  have hr2 : ContDiffOn ℝ 2 r R := hrk.of_le hk2
  have hΩ1 : ContDiffOn ℝ 1 Ω R := hs.2.2.1.of_le (by
    exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
  have hc : ∀ p ∈ R, GT03.constraintU R Ω r φ p = 0 ∧ GT03.constraintV R Ω r φ p = 0 := by
    intro p hp
    have he := hs.2.2.2.2.2.2 p hp
    exact BPIds2.gt04_constraints_of_ray hs.2.1 hr2 hΩ1 hp
      (hs.2.2.2.2.2.1 p hp) he.2.2.2.1 he.2.2.2.2
  refine ⟨hYk.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu,left_mem_uIcc⟩),
    hYk.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨left_mem_uIcc,hv⟩),
    hs.2.2.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu,left_mem_uIcc⟩),
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun v hv => ⟨left_mem_uIcc,hv⟩),?_,?_⟩
  · intro u huI
    have ht := gt10_constraintU_trace hu hv hY2 huI
    have he : GT03.constraintU R Ω r φ (u,v₀) =
        edgeRay (uIcc u₀ u₁) (fun s => Y (s,v₀)) u := by
      simpa only [Y,GT03.constraintU,Real.log_exp] using ht
    exact he.symm.trans (hc (u,v₀) ⟨huI,left_mem_uIcc⟩).1
  · intro v hvI
    have ht := gt10_constraintV_trace hu hv hY2 hvI
    have he : GT03.constraintV R Ω r φ (u₀,v) =
        edgeRay (uIcc v₀ v₁) (fun s => Y (u₀,s)) v := by
      simpa only [Y,GT03.constraintV,Real.log_exp] using ht
    exact he.symm.trans (hc (u₀,v) ⟨left_mem_uIcc,hvI⟩).2

end CriticalCollapse.LocRi191
