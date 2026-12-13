module

public import CriticalCollapse.Proofs.LocRi191.Main

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Filter Topology LocRi191

/-- GT-23#stepping-bootstrap: a next strip `Y` on `[a,b] × [v₁,v₂]`
that starts from the trace of the step `X` on `u = a`, carries the original bottom data and has
radius at least `r₀/2` coincides with `X` on the overlap `[a,s] × [v₁,v₂]` (GT-17 on compact
subrectangles; the two edge traces are equal). -/
theorem step_strip_overlap {k : ℕ} {Λ u₁ s a b v₁ v₂ r₀ : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hr₀ : 0 < r₀) (hu : u₁ ≤ a) (has : a < s) (hsb : s < b) (hv : v₁ < v₂)
    (X : RectangleStep k Λ u₁ s v₁ v₂ r₀ Ωd rd φd)
    {Y : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hY : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc v₁ v₂)
      (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2))
    (hYpos : ∀ p ∈ Icc a b ×ˢ Icc v₁ v₂, r₀ / 2 ≤ (Y p).1)
    (hYL : ∀ v ∈ Icc v₁ v₂,
      Y (a, v) = (X.radius (a, v), Real.log (X.lapse (a, v)), X.scalar (a, v)))
    (hYB : ∀ u ∈ Icc a b, Y (u, v₁) = (rd (u, v₁), Real.log (Ωd (u, v₁)), φd (u, v₁)))
    (hΩd : ∀ u ∈ Icc a b, 0 < Ωd (u, v₁)) :
    ∀ p ∈ Icc a s ×ˢ Icc v₁ v₂,
      X.lapse p = Real.exp (Y p).2.1 ∧ X.radius p = (Y p).1 ∧ X.scalar p = (Y p).2.2 := by
  have hXlap := X.solution.2.2.2.2.2.1
  have hexl : ∀ v ∈ Icc v₁ v₂, Real.exp (Y (a, v)).2.1 = X.lapse (a, v) := by
    intro v hv'
    rw [hYL v hv']
    exact Real.exp_log (hXlap _ ⟨⟨hu, has.le⟩, hv'⟩)
  intro p hp
  by_cases hpa : a = p.1
  · have h := hYL p.2 hp.2
    have h2 := hexl p.2 hp.2
    have e1 : (Y (a, p.2)).1 = X.radius (a, p.2) := by rw [h]
    have e3 : (Y (a, p.2)).2.2 = X.scalar (a, p.2) := by rw [h]
    subst hpa
    simp only [Prod.mk.eta] at h2 e1 e3 ⊢
    exact ⟨h2.symm, e1.symm, e3.symm⟩
  by_cases hpv : v₁ = p.2
  · have hXb := X.bottom p.1 ⟨by linarith [hp.1.1], hp.1.2⟩
    have hYb := hYB p.1 ⟨hp.1.1, by linarith [hp.1.2]⟩
    have hΩ := hΩd p.1 ⟨hp.1.1, by linarith [hp.1.2]⟩
    have hΩ2 : Real.exp (Y (p.1, v₁)).2.1 = Ωd (p.1, v₁) := by
      rw [hYb]; exact Real.exp_log hΩ
    have e1 : (Y (p.1, v₁)).1 = rd (p.1, v₁) := by rw [hYb]
    have e3 : (Y (p.1, v₁)).2.2 = φd (p.1, v₁) := by rw [hYb]
    subst hpv
    simp only [Prod.mk.eta] at hΩ2 e1 e3 hXb ⊢
    exact ⟨hXb.1.trans hΩ2.symm, hXb.2.1.trans e1.symm, hXb.2.2.trans e3.symm⟩
  have hap : a < p.1 := lt_of_le_of_ne hp.1.1 hpa
  have hvp : v₁ < p.2 := lt_of_le_of_ne hp.2.1 hpv
  let Q := Icc a p.1 ×ˢ Icc v₁ p.2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hap).prod (uniqueDiffOn_Icc hvp)
  have hQX : Q ⊆ Icc u₁ s ×ˢ Icc v₁ v₂ := fun q hq =>
    ⟨⟨hu.trans hq.1.1, hq.1.2.trans hp.1.2⟩, hq.2.1, hq.2.2.trans hp.2.2⟩
  have hQY : Q ⊆ Icc a b ×ˢ Icc v₁ v₂ := fun q hq =>
    ⟨⟨hq.1.1, hq.1.2.trans (hp.1.2.trans hsb.le)⟩, hq.2.1, hq.2.2.trans hp.2.2⟩
  have hd := Model2.isDoubleNullSolution_mono X.solution hQX hQ
  have hx := Model2.isDoubleNullSolution_mono hY hQY hQ
  have hxpos : ∀ q ∈ Q, 0 < (Y q).1 := fun q hq =>
    lt_of_lt_of_le (by linarith : 0 < r₀ / 2) (hYpos q (hQY hq))
  have hdpos : ∀ q ∈ Q, 0 < X.radius q := fun q hq =>
    lt_of_lt_of_le (by linarith : 0 < r₀ / 2) (X.radiusLower q (hQX hq))
  have hh := Bnc181.bnc04_rectangle_eq (K := Q) hap.ne hvp.ne hd hx
    (by simpa only [uIcc_of_le hap.le, uIcc_of_le hvp.le] using (Subset.rfl : Q ⊆ Q))
    (fun q hq => hdpos q (by simpa only [uIcc_of_le hap.le, uIcc_of_le hvp.le] using hq))
    (fun q hq => hxpos q (by simpa only [uIcc_of_le hap.le, uIcc_of_le hvp.le] using hq))
    (fun v hvI => by
      have hvI' : v ∈ Icc v₁ v₂ := by
        rw [uIcc_of_le hvp.le] at hvI
        exact ⟨hvI.1, hvI.2.trans hp.2.2⟩
      have h := hYL v hvI'
      refine ⟨(hexl v hvI').symm, ?_, ?_⟩
      · exact congrArg (fun x => x.1) h.symm
      · exact congrArg (fun x => x.2.2) h.symm)
    (fun u huI => by
      have huI' : u ∈ Icc a p.1 := by rw [uIcc_of_le hap.le] at huI; exact huI
      have hXb := X.bottom u ⟨hu.trans huI'.1, huI'.2.trans hp.1.2⟩
      have hYb := hYB u ⟨huI'.1, huI'.2.trans (hp.1.2.trans hsb.le)⟩
      have hΩ := hΩd u ⟨huI'.1, huI'.2.trans (hp.1.2.trans hsb.le)⟩
      have hΩ2 : Real.exp (Y (u, v₁)).2.1 = Ωd (u, v₁) := by
        rw [hYb]; exact Real.exp_log hΩ
      refine ⟨hXb.1.trans hΩ2.symm, hXb.2.1.trans ?_, hXb.2.2.trans ?_⟩
      · exact congrArg (fun x => x.1) hYb.symm
      · exact congrArg (fun x => x.2.2) hYb.symm)
    p (by simpa only [uIcc_of_le hap.le, uIcc_of_le hvp.le] using
      (show p ∈ Q from ⟨⟨hap.le, le_rfl⟩, hvp.le, le_rfl⟩))
  exact hh

/-- GT-23#stepping-bootstrap: the next strip `Y` pastes onto the
step `X` along the overlap, giving a stepped solution on the longer closed rectangle
`[u₁,b] × [v₁,v₂]` with the same left/bottom traces and radius at least `r₀/2`. -/
theorem step_strip_glue {k : ℕ} {Λ u₁ s a b v₁ v₂ r₀ : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hr₀ : 0 < r₀) (hu : u₁ ≤ a) (has : a < s) (hsb : s < b) (hv : v₁ < v₂)
    (X : RectangleStep k Λ u₁ s v₁ v₂ r₀ Ωd rd φd)
    {Y : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hY : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc v₁ v₂)
      (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2))
    (hYpos : ∀ p ∈ Icc a b ×ˢ Icc v₁ v₂, r₀ / 2 ≤ (Y p).1)
    (hYL : ∀ v ∈ Icc v₁ v₂,
      Y (a, v) = (X.radius (a, v), Real.log (X.lapse (a, v)), X.scalar (a, v)))
    (hYB : ∀ u ∈ Icc a b, Y (u, v₁) = (rd (u, v₁), Real.log (Ωd (u, v₁)), φd (u, v₁)))
    (hΩd : ∀ u ∈ Icc a b, 0 < Ωd (u, v₁)) :
    Nonempty (RectangleStep k Λ u₁ b v₁ v₂ r₀ Ωd rd φd) := by
  classical
  have hov := step_strip_overlap hr₀ hu has hsb hv X hY hYpos hYL hYB hΩd
  let E := Icc u₁ b ×ˢ Icc v₁ v₂
  let S := Icc u₁ s ×ˢ Icc v₁ v₂
  let S' := Icc a b ×ˢ Icc v₁ v₂
  let Ωg : ℝ × ℝ → ℝ := fun p => if p.1 ≤ s then X.lapse p else Real.exp (Y p).2.1
  let rg : ℝ × ℝ → ℝ := fun p => if p.1 ≤ s then X.radius p else (Y p).1
  let φg : ℝ × ℝ → ℝ := fun p => if p.1 ≤ s then X.scalar p else (Y p).2.2
  have hEud : UniqueDiffOn ℝ E := (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc hv)
  have hgS : ∀ q ∈ S, Ωg q = X.lapse q ∧ rg q = X.radius q ∧ φg q = X.scalar q := by
    intro q hq
    simp [Ωg, rg, φg, hq.1.2]
  have hgS' : ∀ q ∈ S', Ωg q = Real.exp (Y q).2.1 ∧ rg q = (Y q).1 ∧ φg q = (Y q).2.2 := by
    intro q hq
    by_cases hqs : q.1 ≤ s
    · have h := hov q ⟨⟨hq.1.1, hqs⟩, hq.2⟩
      simp only [Ωg, rg, φg, hqs, ite_true]
      exact h
    · simp [Ωg, rg, φg, hqs]
  have hsol : IsDoubleNullSolution k Λ E Ωg rg φg := by
    apply doubleNullSolution_of_local_models X.solution.1 hEud
    intro p hp
    by_cases hps : p.1 < s
    · refine ⟨S, X.lapse, X.radius, X.scalar, ⟨⟨hp.1.1, hps.le⟩, hp.2⟩, X.solution, ?_,
        fun q hq => (hgS q hq).1, fun q hq => (hgS q hq).2.1, fun q hq => (hgS q hq).2.2⟩
      have hn : Iio s ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
        (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hps, trivial⟩
      filter_upwards [hn] with q hq
      have hq1 : q.1 < s := hq.1
      apply propext
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h1, hq1.le⟩, h3⟩
    · have hps' : s ≤ p.1 := not_lt.1 hps
      refine ⟨S', fun p => Real.exp (Y p).2.1, fun p => (Y p).1, fun p => (Y p).2.2,
        ⟨⟨by linarith, hp.1.2⟩, hp.2⟩, hY, ?_,
        fun q hq => (hgS' q hq).1, fun q hq => (hgS' q hq).2.1, fun q hq => (hgS' q hq).2.2⟩
      have hn : Ioi a ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨(show a < p.1 by linarith), trivial⟩
      filter_upwards [hn] with q hq
      have hq1 : a < q.1 := hq.1
      apply propext
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨⟨hq1.le, h2⟩, h3⟩
  have hpos : ∀ p ∈ E, r₀ / 2 ≤ rg p := by
    intro p hp
    by_cases hps : p.1 ≤ s
    · simp only [rg, hps, ite_true]
      exact X.radiusLower p ⟨⟨hp.1.1, hps⟩, hp.2⟩
    · simp only [rg, hps, ite_false]
      exact hYpos p ⟨⟨by linarith [not_le.1 hps], hp.1.2⟩, hp.2⟩
  refine ⟨{ lapse := Ωg
            radius := rg
            scalar := φg
            solution := hsol
            radiusLower := hpos
            left := ?_
            bottom := ?_ }⟩
  · intro v hv'
    have h := X.left v hv'
    have := hgS (u₁, v) ⟨⟨le_rfl, by linarith⟩, hv'⟩
    exact ⟨this.1.trans h.1, this.2.1.trans h.2.1, this.2.2.trans h.2.2⟩
  · intro u hu'
    by_cases hus : u ≤ s
    · have h := X.bottom u ⟨hu'.1, hus⟩
      have := hgS (u, v₁) ⟨⟨hu'.1, hus⟩, le_rfl, hv.le⟩
      exact ⟨this.1.trans h.1, this.2.1.trans h.2.1, this.2.2.trans h.2.2⟩
    · have hua : a ≤ u := by linarith [not_le.1 hus]
      have hYb := hYB u ⟨hua, hu'.2⟩
      have hΩ := hΩd u ⟨hua, hu'.2⟩
      have := hgS' (u, v₁) ⟨⟨hua, hu'.2⟩, le_rfl, hv.le⟩
      refine ⟨this.1.trans ?_, this.2.1.trans ?_, this.2.2.trans ?_⟩
      · rw [hYb]; exact Real.exp_log hΩ
      · exact congrArg (fun x => x.1) hYb
      · exact congrArg (fun x => x.2.2) hYb

end CriticalCollapse.Smr207
