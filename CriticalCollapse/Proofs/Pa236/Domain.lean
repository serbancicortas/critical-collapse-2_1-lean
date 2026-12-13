module

public import CriticalCollapse.Proofs.Bt233.Development

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L72–74): an auxiliary domain is
accumulated by its interior, including the characteristic edges; this follows
from the source development's relative openness, without continuation. -/
theorem p52gPa_domain_calculus {k : ℕ} {Λ uIn ε T S : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} {y : ℝ → ℝ}
    (hεin : ε < -uIn) (hT : 0 < T)
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y) :
    m.domain ⊆ closure (interior m.domain) := by
  have hab : uIn < -ε := by linarith
  let R := Icc uIn (-ε) ×ˢ Icc 0 T
  have hR : R ⊆ closure (interior R) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨uIn,left_mem_Icc.mpr hab.le,-ε,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩).2
  obtain ⟨O,hO,hDO⟩ := m.relativeOpen
  intro p hp
  have hpO : p ∈ O := by rw [hDO] at hp; exact hp.1
  have hpR : p ∈ R := m.sub hp
  have hh : p ∈ closure (O ∩ interior R) := hO.inter_closure ⟨hpO,hR hpR⟩
  apply closure_mono (t := interior m.domain) ?_ hh
  apply (hO.inter isOpen_interior).subset_interior_iff.mpr
  intro q hq
  rw [hDO]
  exact ⟨hq.1,interior_subset hq.2⟩

/-- Graph node P52G-PA (P52-GAPS L60, Step 0): the source radius jet
matching also gives its tangential derivative on the bottom edge. -/
theorem p52gPa_bottom_mixedJets {k : ℕ} {a b : ℝ}
    {B D : Set (ℝ × ℝ)} {r ra : ℝ × ℝ → ℝ}
    (hab : a < b) (hB : UniqueDiffOn ℝ B) (hD : UniqueDiffOn ℝ D)
    (hb : ∀ u ∈ Icc a b, (u,0) ∈ B)
    (hd : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hr : ContDiffOn ℝ (k+1 : ℕ) r B)
    (hra : ContDiffOn ℝ (k+1 : ℕ) ra D)
    (hjets : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV D)^[j] ra) (u,0) = ((partialV B)^[j] r) (u,0)) :
    ∀ u ∈ Icc a b, ∀ j ≤ k,
      partialU D ((partialV D)^[j] ra) (u,0) =
        partialU B ((partialV B)^[j] r) (u,0) := by
  intro u hu j hj
  have hreg : ContDiffOn ℝ 1 ((partialV B)^[j] r) B :=
    Calc.contDiffOn_iterate_partialV hB j 1 (hr.of_le (by norm_cast; omega))
  have hrega : ContDiffOn ℝ 1 ((partialV D)^[j] ra) D :=
    Calc.contDiffOn_iterate_partialV hD j 1 (hra.of_le (by norm_cast; omega))
  have hl : HasDerivWithinAt (fun t : ℝ => (t,(0:ℝ))) (1,0) (Icc a b) u :=
    (hasDerivWithinAt_id u (Icc a b)).prodMk
      (hasDerivWithinAt_const u (Icc a b) (0:ℝ))
  have hbr := (hreg.differentiableOn one_ne_zero (u,0) (hb u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u hl hb
  have har := (hrega.differentiableOn one_ne_zero (u,0) (hd u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u hl hd
  have he : EqOn (fun t => ((partialV D)^[j] ra) (t,0))
      (fun t => ((partialV B)^[j] r) (t,0)) (Icc a b) :=
    fun t ht => hjets t ht j hj
  have ha := har.derivWithin (uniqueDiffOn_Icc hab u hu)
  have hb' := hbr.derivWithin (uniqueDiffOn_Icc hab u hu)
  simp only [Function.comp_def] at ha hb'
  change derivWithin (fun t => ((partialV D)^[j] ra) (t,0)) (Icc a b) u =
    partialU D ((partialV D)^[j] ra) (u,0) at ha
  change derivWithin (fun t => ((partialV B)^[j] r) (t,0)) (Icc a b) u =
    partialU B ((partialV B)^[j] r) (u,0) at hb'
  exact ha.symm.trans ((derivWithin_congr he (he hu)).trans hb')

end CriticalCollapse.Pa236
