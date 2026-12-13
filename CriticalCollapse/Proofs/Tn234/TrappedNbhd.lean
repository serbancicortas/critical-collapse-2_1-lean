module

public import CriticalCollapse.Proofs.Fs224.NoTrapping
public import CriticalCollapse.Proofs.Fs224.Closure
public import CriticalCollapse.Proofs.Geom.ShiftStrictPast
public import CriticalCollapse.Proofs.CentreGauge2.GT09

@[expose] public section
namespace CriticalCollapse.Tn234
open Set

/-- Graph node SPB-TN (with ): let `Λ < 0`
and let `D` be a maximal development with centre endpoint `b_Γ = {(t*,t*)}`, `0 < t* < 2 r_in`.
For every `q ∈ T \ D` with `u_q < t*` there is `x ∈ D` with `∂_v r(x) < 0` and `x ≪ q`
(`u_x < u_q`, `v_x < v_q`); hence every `p ∈ D` with `p ≥ x`, in particular every `p ∈ D` with
`u_p > u_x`, `v_p > v_x`, is trapped (`∂_v r(p) < 0`). -/
theorem spbTn_trappedNeighbourhood {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (_h0 : 0 < tS)
    (_htS : tS < 2 * rIn) :
    ∀ q ∈ domainOfDependence rIn \ D, q.1 < tS →
      ∃ x ∈ D, partialV D r x < 0 ∧ x.1 < q.1 ∧ x.2 < q.2 ∧
        (∀ p ∈ D, x ≤ p → partialV D r p < 0) ∧
        (∀ p ∈ D, x.1 < p.1 → x.2 < p.2 → partialV D r p < 0) := by
  classical
  intro q hq hqt
  have hd := hm.1
  -- the centre structure: GT-26(a,b)
  have hne : D ≠ domainOfDependence rIn :=
    ((Fs224.gt26ab hd).2.2).mpr ⟨_, hb ▸ Set.mem_singleton _⟩
  obtain ⟨-, -, hdiag, hend⟩ := Fs224.gt26_proper_centre hd hne
  have htime : Fs224.centreTime D = tS := by
    have h1 : ((Fs224.centreTime D, Fs224.centreTime D) : ℝ × ℝ) = (tS, tS) := by
      have := hend ▸ hb
      exact Set.singleton_eq_singleton_iff.mp this
    exact congrArg Prod.fst h1
  -- step 1: a first singular point y ≤ q (BP-FSP)
  obtain ⟨-, -, ⟨x0, hx0⟩, hfsp⟩ := Geom.bpFsp_firstSingularPoint hd hq
  obtain ⟨hy, hy1, hy2⟩ := hfsp x0 hx0
  have hyT : x0 ∈ domainOfDependence rIn := hy.1.1
  have hyD : x0 ∉ D := hy.1.2
  -- step 2: y is off the centre, with u_y > 0
  have hyoff : x0 ∉ centerLine := by
    intro hc
    have hc' : x0.1 = x0.2 := hc
    have hmem : x0.1 ∈ {s | (s, s) ∈ D} := by
      rw [hdiag, htime]
      exact ⟨hyT.1, lt_of_le_of_lt hy1 hqt⟩
    apply hyD
    have : x0 = (x0.1, x0.1) := Prod.ext rfl hc'.symm
    rw [this]
    exact hmem
  have hy0 : 0 < x0.1 := by
    by_contra hcon
    have he : x0.1 = 0 := le_antisymm (le_of_not_gt hcon) hyT.1
    exact hyD (hd.2.2.2.2.1 ⟨he, hyT.1.trans hyT.2.1, hyT.2.2⟩)
  -- step 3: a trapped point z in P(y) \ {y} (GT-25(a))
  have hz : ∃ z ∈ Geom.pastBox rIn x0 \ {x0}, partialV D r z < 0 := by
    by_contra hcon
    push Not at hcon
    exact hyoff ((Fs224.gt25 hm hΛ).1 x0 hy hcon)
  obtain ⟨z, hzP, hzr⟩ := hz
  have hzD : z ∈ D := hy.2 hzP
  -- step 4: shift z to x ≪ y
  obtain ⟨η₀, hη₀, hshift⟩ := Geom.spbTn_shiftToStrictPast hd hyT hyoff hy0 hzP hzD hzr
  obtain ⟨hxD, hxr, hx1, hx2⟩ := hshift (η₀ / 2) (by linarith) (by linarith)
  set x := Geom.shiftPoint x0 z (η₀ / 2) with hx
  -- step 5: x ≪ y ≤ q, and GT-09(b)
  have hxq1 : x.1 < q.1 := lt_of_lt_of_le hx1 hy1
  have hxq2 : x.2 < q.2 := lt_of_lt_of_le hx2 hy2
  have hfut : ∀ p ∈ D, x ≤ p → partialV D r p < 0 := by
    intro p hp hxp
    exact ((CentreGauge2.gt09_trappedRegion hd).2.1 x ⟨hxD, hxr⟩ p hp hxp).2
  exact ⟨x, hxD, hxr, hxq1, hxq2, hfut,
    fun p hp h1 h2 => hfut p hp ⟨h1.le, h2.le⟩⟩

end CriticalCollapse.Tn234
