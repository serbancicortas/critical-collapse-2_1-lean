module

public import CriticalCollapse.Proofs.Gcc258.Centre
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set LocRi191 Loc4 GtCt14 SmallSet2.Unique CentreExt

/-- Graph node GT-CONT-C, step 1: the centre
solution has exactly the normalization required for mixed developments. -/
theorem gtContC_centreConditions {Λ t₀ δ : ℝ} {a : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) {X : Triple} (hX : X ∈ classUJ Λ a t₀ δ) :
    ∀ t ∈ Icc t₀ (t₀+δ), toNullField X.1 (t,t) = 0 ∧
      partialV (centreTriangle t₀ (t₀+δ)) (toNullField X.1) (t,t) = 1/2 ∧
      Real.exp (toNullField X.2.1 (t,t)) = 1 ∧ toNullField X.2.2 (t,t) = a t := by
  intro t ht
  have hc := LocexFrozen208.nullCentreData hδ hX
  obtain ⟨_,hv,_,_,hΩ⟩ := GT14p2.gt14p_centre_first_jets (by linarith : t₀ < t₀+δ)
    (gtCt14_waveSystem hΛ hδ hX) hc ht
  exact ⟨(hc t ht).1,hv,hΩ,(hc t ht).2.2.2.2.1⟩

/-- Graph node GT-CONT-C, steps 1–2: any two
classical source pieces agree at p when they contain its centre triangle and
have the same normalized centre data. Both within-domain derivative changes
are proved by restriction to that triangle. -/
theorem gtContC_compareAt {k : ℕ} {Λ : ℝ} {S T : Set (ℝ × ℝ)} {a : ℝ → ℝ}
    (hΛ : Λ < 0) {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ S Ω r φ) (ht : IsDoubleNullSolution k Λ T Ω' r' φ')
    {p : ℝ × ℝ} (hp : p.1 ≤ p.2)
    (hS : centreTriangle p.1 p.2 ⊆ S) (hT : centreTriangle p.1 p.2 ⊆ T)
    (hpos : ∀ q ∈ S, q.1 < q.2 → 0 < r q)
    (hpos' : ∀ q ∈ T, q.1 < q.2 → 0 < r' q)
    (hc : ∀ t ∈ Icc p.1 p.2, r (t,t) = 0 ∧ partialV S r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = a t)
    (hc' : ∀ t ∈ Icc p.1 p.2, r' (t,t) = 0 ∧ partialV T r' (t,t) = 1/2 ∧
      Ω' (t,t) = 1 ∧ φ' (t,t) = a t) :
    Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  rcases eq_or_lt_of_le hp with he | hlt
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hm : p.1 ∈ Icc p.1 p.2 := ⟨le_rfl,hp⟩
    rw [ep]
    exact ⟨(hc _ hm).2.2.1.trans (hc' _ hm).2.2.1.symm,
      (hc _ hm).1.trans (hc' _ hm).1.symm,
      (hc _ hm).2.2.2.trans (hc' _ hm).2.2.2.symm⟩
  · have hQ := uniqueDiffOn_centreTriangle hlt
    have HS := gtContU_solution_two (Model2.isDoubleNullSolution_mono hs hS hQ)
    have HT := gtContU_solution_two (Model2.isDoubleNullSolution_mono ht hT hQ)
    have hv : ∀ t ∈ Icc p.1 p.2,
        partialV (centreTriangle p.1 p.2) r (t,t) = 1/2 := by
      intro t ht'
      have hm : (t,t) ∈ centreTriangle p.1 p.2 := ⟨ht'.1,le_rfl,ht'.2⟩
      exact (Model2.partialV_subset hS hQ hm
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hS hm))).trans (hc t ht').2.1
    have hv' : ∀ t ∈ Icc p.1 p.2,
        partialV (centreTriangle p.1 p.2) r' (t,t) = 1/2 := by
      intro t ht'
      have hm : (t,t) ∈ centreTriangle p.1 p.2 := ⟨ht'.1,le_rfl,ht'.2⟩
      exact (Model2.partialV_subset hT hQ hm
        (ht.2.2.2.1.differentiableOn (by norm_num) _ (hT hm))).trans (hc' t ht').2.1
    have H := Bnc181.bnc04_centreTriangle_eq hΛ hlt HS HT
      (fun q hq => hpos q (hS hq)) (fun q hq => hpos' q (hT hq))
      (fun t ht' => (hc t ht').1) (fun t ht' => (hc' t ht').1) hv hv'
      (fun t ht' => (hc t ht').2.2.1) (fun t ht' => (hc' t ht').2.2.1)
      (fun t ht' => (hc t ht').2.2.2.trans (hc' t ht').2.2.2.symm)
    have hpm : p ∈ centreTriangle p.1 p.2 := ⟨le_rfl,hp,le_rfl⟩
    exact ⟨H.1 hpm,H.2.1 hpm,H.2.2 hpm⟩

end CriticalCollapse.Gcc258
