module

public import CriticalCollapse.Proofs.RrChainB.JetLinearity
public import CriticalCollapse.Proofs.RrChainB.CenterDifference
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set J0c RiEps

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.1–2.2 and Remark 2.2):
on an actual common source centre tube, both frozen solutions give the
source radius/scalar jets, and every mixed derivative of the actual delta
scalar through order three vanishes. This theorem proves the analytic
statement on a supplied C3 tube; it does not assert existence of that tube. -/
theorem rr63Dc2J_onSourceTube {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {Λ c eps a b h : ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    (hB : HasCenterData D (fun s => -c*Real.log (-s)) O r phi)
    (hE : HasCenterData D (fun s => -((1-eps)*c)*Real.log (-s)) OE rE phiE)
    (hab : a < b) (hb : b < 0) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D) :
    ContDiffOn ℝ 3 (scalarDifference phi phiE eps) D ∧
    ∀ s ∈ Icc a b,
      let g := fun t => phiE (t,t)
      let g2 := derivWithin (derivWithin g (Icc a b)) (Icc a b) s
      partialU D rE (s,s) = -1/2 ∧
      partialU D (partialV D rE) (s,s) = 0 ∧
      partialV D (partialV D rE) (s,s) = 0 ∧
      partialU D (partialU D rE) (s,s) = 0 ∧
      partialU D phiE (s,s) = partialV D phiE (s,s) ∧
      partialU D (partialV D phiE) (s,s) = g2/8 ∧
      partialV D (partialV D phiE) (s,s) = 3*g2/8 ∧
      partialU D (partialU D phiE) (s,s) = 3*g2/8 ∧
      ∀ i j : ℕ, i+j ≤ 3 →
        (partialU D)^[i] ((partialV D)^[j] (scalarDifference phi phiE eps)) (s,s) = 0 := by
  have hdiag (s : ℝ) (hs' : s ∈ Icc a b) : (s,s) ∈ D := by
    simpa using htube s hs' 0 ⟨le_rfl,hh.le⟩
  let C : RegularCentre := {
    D := D, a := a, b := b, h := h, Λ := Λ, radius := r, scalar := phi, lapse := O,
    hab := hab, hb := hb, hh := hh, unique := hs.2.1,
    radiusC2 := hs.2.2.2.1.of_le (by norm_num), scalarC2 := hs.2.2.2.2.1.of_le (by norm_num),
    segment := htube,
    radiusZero := fun s hs' => (hB.1 (s,s) (hdiag s hs')).2.mpr (by rfl),
    radiusV := fun s hs' => (hB.2 (s,s) (hdiag s hs') rfl).1,
    waveScalar := fun p hp => (hs.2.2.2.2.2.2 p hp).1,
    waveRadius := fun p hp => (hs.2.2.2.2.2.2 p hp).2.1 }
  let E : RegularCentre := {
    D := D, a := a, b := b, h := h, Λ := Λ, radius := rE, scalar := phiE, lapse := OE,
    hab := hab, hb := hb, hh := hh, unique := he.2.1,
    radiusC2 := he.2.2.2.1.of_le (by norm_num), scalarC2 := he.2.2.2.2.1.of_le (by norm_num),
    segment := htube,
    radiusZero := fun s hs' => (hE.1 (s,s) (hdiag s hs')).2.mpr (by rfl),
    radiusV := fun s hs' => (hE.2 (s,s) (hdiag s hs') rfl).1,
    waveScalar := fun p hp => (he.2.2.2.2.2.2 p hp).1,
    waveRadius := fun p hp => (he.2.2.2.2.2.2 p hp).2.1 }
  have hCJ (s : ℝ) (hs' : s ∈ Icc a b) : C.trace s = -c*Real.log (-s) :=
    (hB.2 (s,s) (hdiag s hs') rfl).2.1
  have hEJ (s : ℝ) (hs' : s ∈ Icc a b) : E.trace s = -((1-eps)*c)*Real.log (-s) :=
    (hE.2 (s,s) (hdiag s hs') rfl).2.1
  have H := rr63Dc2J_centreDifference C E rfl rfl
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
    (he.2.2.2.1.of_le (by norm_num)) he.2.2.2.2.1 hCJ hEJ
  constructor
  · simpa only [C,E,inter_self] using H.1
  intro s hs'
  obtain ⟨rU,rUV,rVV,rUU,pU,pV,pUV,pVV,pUU⟩ := rr63Dc2J0 E hs'
  refine ⟨rU,rUV,rVV,rUU,pU.trans pV.symm,pUV,pVV,pUU,?_⟩
  intro i j hij
  obtain ⟨h0,hU,hV,hUV,hVV,hUU,hVVV,hUVV,hUUV,hUUU⟩ := H.2 s hs'
  simp only [C,E] at h0 hU hV hUV hVV hUU hVVV hUVV hUUV hUUU
  unfold scalarDifference
  rw [mixedJet_sub_constMul hs.2.1 3 he.2.2.2.2.1 hs.2.2.2.2.1 (1-eps) i j hij
    (s,s) (hdiag s hs')]
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  interval_cases i <;> interval_cases j
  all_goals first
    | omega
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using h0
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hU
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hUV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hVV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hUU
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hVVV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hUVV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hUUV
    | simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using hUUU

end CriticalCollapse.RrChainB
