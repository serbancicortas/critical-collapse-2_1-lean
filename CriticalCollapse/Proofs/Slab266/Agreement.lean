module

public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Slab266
open Set LocRi191

/-- Graph node GT-CONT-SLAB, agreement: the
new positive-radius rectangle solution agrees with the old backward
development throughout their overlap. GT-17 is applied separately on
R_x=[u_x,t] times [b,xi_x], contained in the old domain by backward pastness.
No rectangularity of the entire overlap is assumed. -/
theorem gtContSlab_agree {k : ℕ} {Λ l t b h : ℝ}
    {K A G : Set (ℝ × ℝ)} {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ K A G a Ωd rd φd)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hQ : Icc l t ×ˢ Icc b h ⊆ K \ G)
    (hs : IsDoubleNullSolution k Λ (Icc l t ×ˢ Icc b h) Ω r φ)
    (hpos : ∀ p ∈ Icc l t ×ˢ Icc b h, 0 < r p)
    (hL : ∀ v ∈ Icc b h,
      d.lapse (t,v) = Ω (t,v) ∧ d.radius (t,v) = r (t,v) ∧ d.scalar (t,v) = φ (t,v))
    (hB : ∀ u ∈ Icc l t,
      d.lapse (u,b) = Ω (u,b) ∧ d.radius (u,b) = r (u,b) ∧ d.scalar (u,b) = φ (u,b)) :
    EqOn d.lapse Ω (d.domain ∩ (Icc l t ×ˢ Icc b h)) ∧
      EqOn d.radius r (d.domain ∩ (Icc l t ×ˢ Icc b h)) ∧
      EqOn d.scalar φ (d.domain ∩ (Icc l t ×ˢ Icc b h)) := by
  have heq : ∀ p ∈ d.domain ∩ (Icc l t ×ˢ Icc b h),
      d.lapse p = Ω p ∧ d.radius p = r p ∧ d.scalar p = φ p := by
    intro p hp
    by_cases hu : p.1 = t
    · simpa only [← hu,Prod.mk.eta] using hL p.2 hp.2.2
    by_cases hv : b = p.2
    · simpa only [hv,Prod.mk.eta] using hB p.1 hp.2.1
    let R := Icc p.1 t ×ˢ Icc b p.2
    have hR : UniqueDiffOn ℝ R :=
      (uniqueDiffOn_Icc (lt_of_le_of_ne hp.2.1.2 hu)).prod
        (uniqueDiffOn_Icc (lt_of_le_of_ne hp.2.2.1 hv))
    have hRQ : R ⊆ Icc l t ×ˢ Icc b h := by
      intro q hq
      exact ⟨⟨hp.2.1.1.trans hq.1.1,hq.1.2⟩,hq.2.1,hq.2.2.trans hp.2.2.2⟩
    have hRD : R ⊆ d.domain := by
      intro q hq
      exact d.past.2 p hp.1 q (hQ (hRQ hq)).1 ⟨hq.1.1,hq.2.2⟩
    have hd := Model2.isDoubleNullSolution_mono d.solution hRD hR
    have he := Model2.isDoubleNullSolution_mono hs hRQ hR
    have HH := Bnc181.bnc04_rectangle_eq (Ne.symm hu) hv hd he
      (by simpa only [uIcc_of_ge hp.2.1.2,uIcc_of_le hp.2.2.1] using (Subset.rfl : R ⊆ R))
      (fun q hq => by
        have hqR : q ∈ R := by simpa only [uIcc_of_ge hp.2.1.2,uIcc_of_le hp.2.2.1] using hq
        exact d.positive q (hRD hqR) (hQ (hRQ hqR)).2)
      (fun q hq => hpos q (hRQ (by
        simpa only [uIcc_of_ge hp.2.1.2,uIcc_of_le hp.2.2.1] using hq)))
      (fun v hv' => hL v ⟨(by simpa only [uIcc_of_le hp.2.2.1] using hv' : v ∈ Icc b p.2).1,
        (by simpa only [uIcc_of_le hp.2.2.1] using hv' : v ∈ Icc b p.2).2.trans hp.2.2.2⟩)
      (fun u hu' => hB u ⟨hp.2.1.1.trans
        (by simpa only [uIcc_of_ge hp.2.1.2] using hu' : u ∈ Icc p.1 t).1,
        (by simpa only [uIcc_of_ge hp.2.1.2] using hu' : u ∈ Icc p.1 t).2⟩)
    exact HH p (by simpa only [uIcc_of_ge hp.2.1.2,uIcc_of_le hp.2.2.1] using
      (show p ∈ R from ⟨⟨le_rfl,hp.2.1.2⟩,hp.2.2.1,le_rfl⟩))
  exact ⟨fun p hp => (heq p hp).1,fun p hp => (heq p hp).2.1,
    fun p hp => (heq p hp).2.2⟩

end CriticalCollapse.Slab266
