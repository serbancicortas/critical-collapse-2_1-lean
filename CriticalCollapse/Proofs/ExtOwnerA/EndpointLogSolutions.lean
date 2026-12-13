module

public import CriticalCollapse.Proofs.ExtOwnerA.EndpointLogWeights
public import CriticalCollapse.Proofs.Fb241.LrWeights
public import CriticalCollapse.Proofs.Fb241.Locality
public import CriticalCollapse.Proofs.Pa236.PositiveJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Fb241 Set Cm232

/-- Endpoint refinement for graph node P52G-LR, an intermediate for P52G-FB (P52-GAPS L79–88):
LR1–LR2 from the PA radius/mixed-radius estimates and A1, on the actual
source solution domains. The qualitative positive background collar and
the nondegenerate auxiliary vertical slice are derived. No off-cone
positivity, global regularity or domain-calculus premise is added. -/
theorem radius_log_solutions_with_coefficient (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀
    {a b T S Λ : ℝ} (_hab : a < b) (_hT : 0 < T) (_hS : 0 < S)
    {Ω r φ Ωa ra φa : ℝ × ℝ → ℝ}
    (_hbg : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc (-S) 0) Ω r φ)
    (_hr0 : ∀ u ∈ Icc a b, 0 < r (u,0))
    {D : Set (ℝ × ℝ)} (_hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (_ha : IsDoubleNullSolution k Λ D Ωa ra φa)
    (_hra : ∀ p ∈ D, 0 < ra p) {p : ℝ × ℝ} (_hp : p ∈ D),
    let I := Icc a b
    let E := I ×ˢ Icc (-S) 0
    ∀ w δ : ℝ, 0 < w → δ ≤ w → 0 < |p.1| → |p.1| ≤ 1 →
    |p.1|/4 ≤ ra p → ra p ≤ |p.1| → |p.1|/4 ≤ r (p.1,0) → r (p.1,0) ≤ |p.1| →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) p| ≤ C*|p.1|^((j:ℝ)*w+1)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV E)^[j] r) (p.1,0)| ≤ C*|p.1|^((j:ℝ)*w+1)) →
      |ra p-r (p.1,0)| ≤ C*p.2*|p.1|^(w+1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) p-
        ((partialV E)^[j] r) (p.1,0)| ≤ C*p.2*|p.1|^((j:ℝ)*w+1+δ)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) p| ≤ C*|p.1|^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU E ((partialV E)^[j] r) (p.1,0)| ≤ C*|p.1|^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) p-
        partialU E ((partialV E)^[j] r) (p.1,0)| ≤ C*p.2*|p.1|^(((j:ℝ)+1)*w)) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        |((partialV D)^[m] (fun p => Real.log (ra p))) p| ≤ K*|p.1|^((m:ℝ)*w) ∧
        |((partialV E)^[m] (fun p => Real.log (r p))) (p.1,0)| ≤ K*|p.1|^((m:ℝ)*w) ∧
        |((partialV D)^[m] (fun p => Real.log (ra p))) p-
          ((partialV E)^[m] (fun p => Real.log (r p))) (p.1,0)| ≤ K*p.2*|p.1|^((m:ℝ)*w+δ)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) p| ≤ K*|p.1|^((j:ℝ)*w-1) ∧
        |partialU E ((partialV E)^[j] (fun p => Real.log (r p))) (p.1,0)| ≤ K*|p.1|^((j:ℝ)*w-1) ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) p-
          partialU E ((partialV E)^[j] (fun p => Real.log (r p))) (p.1,0)| ≤ K*p.2*|p.1|^((j:ℝ)*w-1+δ)) := by
  obtain ⟨K,hK,hbound⟩ := radius_log_weights_with_coefficient k C hC
  refine ⟨K,hK,?_⟩
  intro a b T S Λ hab hT hS Ω r φ Ωa ra φa hbg hr0 D hrel ha hra p hp
  dsimp only
  intro w δ hw hδ hx hx1 hrlo hrhi hrblo hrbhi hfb hgb hinc hdiff hY hZ hdYZ
  let I := Icc a b
  let B := I ×ˢ Icc (-S) 0
  obtain ⟨s,hs,hsS,hrpos⟩ := Pa236.p52gPa_positive_background_strip hS
    hbg.2.2.2.1.continuousOn hr0
  let Bs := I ×ˢ Icc (-s) 0
  have hBs : Bs ⊆ B := prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)
  have hBsU : UniqueDiffOn ℝ Bs := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hsols := Model2.isDoubleNullSolution_mono hbg hBs hBsU
  have hpoint : p ∈ Icc a b ×ˢ Icc 0 T := by
    obtain ⟨O,_,hDO⟩ := hrel
    rw [hDO] at hp
    exact hp.2
  have hj (f : ℝ × ℝ → ℝ) (n : ℕ) :
      ((partialV Bs)^[n] f) (p.1,0) = ((partialV B)^[n] f) (p.1,0) :=
    (p52gFb_normal_germ (p52gFb_strip_germ I hs hsS) n f).2
  have hmix (f : ℝ × ℝ → ℝ) (n : ℕ) :
      partialU Bs ((partialV Bs)^[n] f) (p.1,0) =
        partialU B ((partialV B)^[n] f) (p.1,0) :=
    p52gFb_mixed_germ (p52gFb_strip_germ I hs hsS) n f
  have hrectCl {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
      Icc a b ×ˢ Icc c d ⊆ closure (interior (Icc a b ×ˢ Icc c d)) :=
    product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨c,left_mem_Icc.mpr hcd.le,d,right_mem_Icc.mpr hcd.le,hcd.ne⟩
  have hDc : D ⊆ closure (interior D) := by
    intro q hq
    obtain ⟨a',b',c',d',hab',hcd',_hA,_hJ,hqQ,hQD,_hN⟩ := exists_local_rectangle hab hT hrel hq
    exact closure_mono (interior_mono hQD) (hrectCl hab' hcd' hqQ)
  obtain ⟨a',b',c',d',hab',hcd',_hA,_hJ,hpQ,hQD,_hN⟩ := exists_local_rectangle hab hT hrel hp
  have htraceD : ∀ v ∈ Icc c' d', (p.1,v) ∈ D := fun v hv => hQD ⟨hpQ.1,hv⟩
  have htraceB : ∀ v ∈ Icc (-s) 0, (p.1,v) ∈ Bs := fun v hv => ⟨hpoint.1,hv⟩
  have hb := hbound Bs D r ra hBsU ha.2.1 (hrectCl hab (by linarith)) hDc
    hsols.2.2.2.1 ha.2.2.2.1 hrpos hra
    (Icc c' d') (Icc (-s) 0) (uniqueDiffOn_Icc hcd') (uniqueDiffOn_Icc (by linarith))
    p.1 p.2 |p.1| w δ hpQ.2 ⟨by linarith,le_rfl⟩ hx hx1 hw hδ hpoint.2.1
    htraceD htraceB hrlo hrhi hrblo hrbhi hfb
    (fun j hj0 hjk => by rw [hj r j]; exact hgb j hj0 hjk) hinc
    (fun j hj0 hjk => by rw [hj r j]; exact hdiff j hj0 hjk) hY
    (fun j hjk => by rw [hmix r j]; exact hZ j hjk)
    (fun j hjk => by rw [hmix r j]; exact hdYZ j hjk)
  constructor
  · intro m hm hmk
    obtain ⟨ha,hb,hd⟩ := hb.1 m hm hmk
    rw [hj (fun q => Real.log (r q)) m] at hb hd
    exact ⟨ha,hb,hd⟩
  · intro j hjk
    obtain ⟨ha,hb,hd⟩ := hb.2 j hjk
    rw [hmix (fun q => Real.log (r q)) j] at hb hd
    exact ⟨ha,hb,hd⟩

end CriticalCollapse.ExtOwnerA
