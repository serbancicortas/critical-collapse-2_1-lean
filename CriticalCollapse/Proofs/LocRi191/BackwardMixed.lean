module

public import CriticalCollapse.Proofs.LocRi191.Backward

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set CentreExt DoubleNull

/-- Graph node GT-CONT-U(a): the mixed compact
past sets have unique within-domain derivatives, including all their edges. -/
theorem gtContU_uniqueDiff_kM {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    UniqueDiffOn ℝ (Geom.kM a b c) := by
  have hconv : Convex ℝ (Geom.kM a b c) := by
    intro x hx y hy α β hα hβ hsum
    have he : ∀ z : ℝ, z = α*z+β*z := fun z => by rw [← add_mul, hsum, one_mul]
    change a ≤ α*x.1+β*y.1 ∧ α*x.1+β*y.1 ≤ b ∧
      α*x.1+β*y.1 ≤ α*x.2+β*y.2 ∧ α*x.2+β*y.2 ≤ c
    refine ⟨?_, ?_, Geom.convComb_le hα hβ hx.2.2.1 hy.2.2.1, ?_⟩
    · rw [he a]; exact Geom.convComb_le hα hβ hx.1 hy.1
    · rw [he b]; exact Geom.convComb_le hα hβ hx.2.1 hy.2.1
    · rw [he c]; exact Geom.convComb_le hα hβ hx.2.2.2 hy.2.2.2
  have hopen : IsOpen (Ioo a b ×ˢ Ioo b c) := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ioo a b ×ˢ Ioo b c ⊆ Geom.kM a b c := by
    intro p hp
    exact ⟨hp.1.1.le, hp.1.2.le, hp.1.2.le.trans hp.2.1.le, hp.2.2.le⟩
  exact uniqueDiffOn_convex hconv
    ((nonempty_Ioo.mpr hab).prod (nonempty_Ioo.mpr hbc) |>.mono (hopen.subset_interior_iff.mpr hsub))

/-- Graph node GT-CONT-U: every source C^k solution, k>=2,
lies in the C² comparison class, without changing its derivative domain. -/
theorem gtContU_solution_two {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    IsDoubleNullSolution 2 Λ D Ω r φ := by
  refine ⟨le_rfl, hs.2.1, hs.2.2.1.of_le ?_, hs.2.2.2.1.of_le ?_,
    hs.2.2.2.2.1.of_le ?_, hs.2.2.2.2.2⟩
  · exact_mod_cast hs.1
  · exact_mod_cast (show 3 ≤ k+1 by have := hs.1; omega)
  · exact_mod_cast hs.1

/-- Graph node GT-CONT-U(a), mixed case:
backward developments with the same centre and cone data agree on overlaps.
The two compact-past shapes use respectively BNC-04p and centre-triangle uniqueness. -/
theorem gtContU_mixed_overlap {k : ℕ} {Λ u₁ uS X₂ : ℝ}
    (hΛ : Λ < 0) {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d e : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
      (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) :
    EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
      EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
      EqOn d.scalar e.scalar (d.domain ∩ e.domain) := by
  have heq : ∀ p ∈ d.domain ∩ e.domain,
      d.lapse p = e.lapse p ∧ d.radius p = e.radius p ∧ d.scalar p = e.scalar p := by
    intro p hp
    have hpK := d.sub hp.1
    have hed (q : ℝ × ℝ) (hq : q ∈ Geom.dataM u₁ uS X₂) :
        d.lapse q = e.lapse q ∧ d.radius q = e.radius q ∧ d.scalar q = e.scalar q :=
      ⟨(d.data.1 hq).trans (e.data.1 hq).symm,
        (d.data.2.1 hq).trans (e.data.2.1 hq).symm,
        (d.data.2.2 hq).trans (e.data.2.2 hq).symm⟩
    by_cases hu : p.1 = uS
    · exact hed p (Or.inr ⟨hu, ⟨hu ▸ hpK.2.2.1, hpK.2.2.2⟩⟩)
    by_cases hv : p.1 = p.2
    · exact hed p (Or.inl ⟨hv, hpK.1, hpK.2.1⟩)
    have huS : p.1 < uS := lt_of_le_of_ne hpK.2.1 hu
    have huv : p.1 < p.2 := lt_of_le_of_ne hpK.2.2.1 hv
    by_cases hS : uS < p.2
    · let Q := Geom.kM p.1 uS p.2
      have hQ := gtContU_uniqueDiff_kM huS hS
      have hsub (f : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
          (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) (hf : p ∈ f.domain) : Q ⊆ f.domain := by
        intro q hq
        exact f.past.2 p hf q ⟨hpK.1.trans hq.1, hq.2.1, hq.2.2.1,
          hq.2.2.2.trans hpK.2.2.2⟩ ⟨hq.1, hq.2.2.2⟩
      have hd := gtContU_solution_two (Model2.isDoubleNullSolution_mono d.solution (hsub d hp.1) hQ)
      have he := gtContU_solution_two (Model2.isDoubleNullSolution_mono e.solution (hsub e hp.2) hQ)
      have hc (f : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
          (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) (hf : p ∈ f.domain)
          (t : ℝ) (ht : t ∈ Icc p.1 uS) :
          f.radius (t,t) = 0 ∧ partialV Q f.radius (t,t) = 1/2 ∧
            f.lapse (t,t) = 1 ∧ f.scalar (t,t) = a t := by
        have htQ : (t,t) ∈ Q := ⟨ht.1, ht.2, le_rfl, ht.2.trans hS.le⟩
        have hc := f.centre (t,t) ⟨hsub f hf htQ, rfl⟩
        have hv := Model2.partialV_subset (hsub f hf) hQ htQ
          (f.solution.2.2.2.1.differentiableOn (by norm_num) _ (hsub f hf htQ))
        exact ⟨hc.1, hv.trans hc.2.1, hc.2.2⟩
      have hh := Bnc181.bnc04p_core hΛ huS hS hd he
        (fun q hq hn => d.positive q (hsub d hp.1 hq) hn)
        (fun q hq hn => e.positive q (hsub e hp.2 hq) hn)
        (fun t ht => (hc d hp.1 t ht).1) (fun t ht => (hc e hp.2 t ht).1)
        (fun t ht => (hc d hp.1 t ht).2.1) (fun t ht => (hc e hp.2 t ht).2.1)
        (fun t ht => (hc d hp.1 t ht).2.2.1) (fun t ht => (hc e hp.2 t ht).2.2.1)
        (fun t ht => (hc d hp.1 t ht).2.2.2) (fun t ht => (hc e hp.2 t ht).2.2.2)
        (fun v hv => hed _ (Or.inr ⟨rfl, hv.1, hv.2.trans hpK.2.2.2⟩))
      have hpm : p ∈ Q := ⟨le_rfl, hpK.2.1, hpK.2.2.1, le_rfl⟩
      exact ⟨hh.1 hpm, hh.2.1 hpm, hh.2.2 hpm⟩
    · have hpS : p.2 ≤ uS := le_of_not_gt hS
      let Q := centreTriangle p.1 p.2
      have hQ := uniqueDiffOn_centreTriangle huv
      have hsub (f : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
          (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) (hf : p ∈ f.domain) : Q ⊆ f.domain := by
        intro q hq
        exact f.past.2 p hf q ⟨hpK.1.trans hq.1, hq.2.1.trans (hq.2.2.trans hpS),
          hq.2.1, hq.2.2.trans hpK.2.2.2⟩ ⟨hq.1, hq.2.2⟩
      have hd := gtContU_solution_two (Model2.isDoubleNullSolution_mono d.solution (hsub d hp.1) hQ)
      have he := gtContU_solution_two (Model2.isDoubleNullSolution_mono e.solution (hsub e hp.2) hQ)
      have hc (f : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
          (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) (hf : p ∈ f.domain)
          (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
          f.radius (t,t) = 0 ∧ partialV Q f.radius (t,t) = 1/2 ∧
            f.lapse (t,t) = 1 ∧ f.scalar (t,t) = a t := by
        have htQ : (t,t) ∈ Q := ⟨ht.1, le_rfl, ht.2⟩
        have hc := f.centre (t,t) ⟨hsub f hf htQ, rfl⟩
        have hv := Model2.partialV_subset (hsub f hf) hQ htQ
          (f.solution.2.2.2.1.differentiableOn (by norm_num) _ (hsub f hf htQ))
        exact ⟨hc.1, hv.trans hc.2.1, hc.2.2⟩
      have hh := Bnc181.bnc04_centreTriangle_eq hΛ huv hd he
        (fun q hq hn => d.positive q (hsub d hp.1 hq) hn.ne)
        (fun q hq hn => e.positive q (hsub e hp.2 hq) hn.ne)
        (fun t ht => (hc d hp.1 t ht).1) (fun t ht => (hc e hp.2 t ht).1)
        (fun t ht => (hc d hp.1 t ht).2.1) (fun t ht => (hc e hp.2 t ht).2.1)
        (fun t ht => (hc d hp.1 t ht).2.2.1) (fun t ht => (hc e hp.2 t ht).2.2.1)
        (fun t ht => (hc d hp.1 t ht).2.2.2.trans (hc e hp.2 t ht).2.2.2.symm)
      have hpm : p ∈ Q := ⟨le_rfl, hpK.2.2.1, le_rfl⟩
      exact ⟨hh.1 hpm, hh.2.1 hpm, hh.2.2 hpm⟩
  exact ⟨fun p hp => (heq p hp).1, fun p hp => (heq p hp).2.1,
    fun p hp => (heq p hp).2.2⟩

end CriticalCollapse.LocRi191
