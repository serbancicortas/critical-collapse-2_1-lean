module

public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull LocRi191

/-- Graph node BND-POS: the radius wave equation
makes the outgoing derivative decrease along each increasing incoming segment. -/
theorem bndPos_segment {k : ℕ} {Λ u w v : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huw : u ≤ w)
    (hseg : ∀ t ∈ Icc u w, (t,v) ∈ D)
    (hr : ∀ t ∈ Icc u w, 0 ≤ r (t,v)) :
    partialV D r (w,v) ≤ partialV D r (u,v) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1
    norm_cast at hk ⊢
    omega)
  have hi := Energy2.integral_partialU_segment (a := u) (b := w) (V := v) hs.2.1
    (contDiffOn_partialV (n := 1) hr2 hs.2.1)
    (by simpa only [uIcc_of_le huw] using hseg)
  have hn : 0 ≤ (∫ t in u..w, -partialU D (partialV D r) (t,v)) :=
    intervalIntegral.integral_nonneg huw (fun t ht => by
      have he := (hs.2.2.2.2.2.2 (t,v) (hseg t ht)).2.1
      have hm := mul_nonpos_of_nonpos_of_nonneg hΛ
        (mul_nonneg (hs.2.2.2.2.2.1 _ (hseg t ht)).le (hr t ht))
      nlinarith only [he,hm])
  rw [intervalIntegral.integral_neg] at hn
  linarith only [hi,hn]

/-- Graph node BND-POS: automatic outgoing
positivity and the linear radius lower bound on every type-M backward
development. The cone premise is on the derivative of its prescribed trace,
with derivatives taken within the closed cone interval. -/
theorem bndPos {k : ℕ} {Λ u₁ uS X₂ c₁ : ℝ} {a : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hX : uS < X₂) (_hc₁ : 0 < c₁)
    (d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂)
      (Geom.dataM u₁ uS X₂) (Geom.kM u₁ uS X₂ ∩ centerLine) a Ωd rd φd)
    (hcone : ∀ t ∈ Icc uS X₂,
      c₁ ≤ derivWithin (fun s => rd (uS,s)) (Icc uS X₂) t) :
    ∀ p ∈ d.domain, min (1/2) c₁ ≤ partialV d.domain d.radius p ∧
      min (1/2) c₁ * (p.2-p.1) ≤ d.radius p := by
  have hr2 : ContDiffOn ℝ 2 d.radius d.domain := d.solution.2.2.2.1.of_le (by
    have hk := d.solution.1
    norm_cast at hk ⊢
    omega)
  have hr1 : ContDiffOn ℝ 1 d.radius d.domain := hr2.of_le (by norm_num)
  have hc (p : ℝ × ℝ) (hp : p ∈ d.domain) (he : p.1 = p.2) :
      d.radius p = 0 ∧ partialV d.domain d.radius p = 1/2 := by
    have hh := d.centre p ⟨hp,d.sub hp,he⟩
    exact ⟨hh.1,hh.2.1⟩
  have hr (p : ℝ × ℝ) (hp : p ∈ d.domain) : 0 ≤ d.radius p := by
    by_cases he : p.1 = p.2
    · exact (hc p hp he).1.ge
    · exact (d.positive p hp (fun hh => he hh.2)).le
  have hconeV : ∀ t ∈ Icc uS X₂, c₁ ≤ partialV d.domain d.radius (uS,t) := by
    intro t ht
    have hmem : ∀ s ∈ Icc uS X₂, (uS,s) ∈ d.domain :=
      fun s hs => d.contains (Or.inr ⟨rfl,hs⟩)
    have hd := hr1.differentiableOn (by norm_num) _ (hmem t ht)
    have hl : HasDerivWithinAt (fun s : ℝ => (uS,s)) (0,1) (Icc uS X₂) t :=
      (hasDerivWithinAt_const t _ uS).prodMk (hasDerivWithinAt_id t _)
    have hh : HasDerivWithinAt (fun s => d.radius (uS,s))
        (partialV d.domain d.radius (uS,t)) (Icc uS X₂) t :=
      hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hmem
    have he : EqOn (fun s => d.radius (uS,s)) (fun s => rd (uS,s)) (Icc uS X₂) :=
      fun s hs => d.data.2.1 (Or.inr ⟨rfl,hs⟩)
    have heD := derivWithin_congr he (he ht)
    have hb := hcone t ht
    rw [← heD,hh.derivWithin (uniqueDiffOn_Icc hX t ht)] at hb
    exact hb
  have hV : ∀ p ∈ d.domain, min (1/2) c₁ ≤ partialV d.domain d.radius p := by
    intro p hp
    have hpK := d.sub hp
    let w := min uS p.2
    have hpw : p.1 ≤ w := le_min hpK.2.1 hpK.2.2.1
    have hseg : ∀ t ∈ Icc p.1 w, (t,p.2) ∈ d.domain := by
      intro t ht
      exact d.past.2 p hp _ ⟨hpK.1.trans ht.1,
        ht.2.trans (min_le_left _ _),ht.2.trans (min_le_right _ _),hpK.2.2.2⟩
        ⟨ht.1,le_rfl⟩
    have hm := bndPos_segment d.solution hΛ.le hpw hseg (fun t ht => hr _ (hseg t ht))
    apply le_trans _ hm
    rcases le_total p.2 uS with hv | hv
    · have hw : w = p.2 := min_eq_right hv
      have hce := (hc _ (hseg w ⟨hpw,le_rfl⟩) hw).2
      rw [hce]
      exact min_le_left _ _
    · have hw : w = uS := min_eq_left hv
      rw [hw]
      exact (min_le_right _ _).trans (hconeV p.2 ⟨hv,hpK.2.2.2⟩)
  intro p hp
  refine ⟨hV p hp,?_⟩
  have hpK := d.sub hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ d.domain := fun t ht =>
    d.past.2 p hp _ ⟨hpK.1,hpK.2.1,ht.1,ht.2.trans hpK.2.2.2⟩ ⟨le_rfl,ht.2⟩
  have hi := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1) d.solution.2.1 hr1
    (by simpa only [uIcc_of_le hpK.2.2.1] using hseg)
  have hvc := (contDiffOn_partialV (n := 1) hr2 d.solution.2.1).continuousOn
  have hint : IntervalIntegrable (fun t => partialV d.domain d.radius (p.1,t)) volume p.1 p.2 :=
    (hvc.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hpK.2.2.1
  have hh := intervalIntegral.integral_mono_on hpK.2.2.1 intervalIntegrable_const hint
    (fun t ht => hV _ (hseg t ht))
  rw [intervalIntegral.integral_const,hi,(hc _ (hseg p.1 ⟨le_rfl,hpK.2.2.1⟩) rfl).1,
    sub_zero] at hh
  simpa only [smul_eq_mul,mul_comm] using hh

end CriticalCollapse.Ri211
