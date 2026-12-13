module

public import CriticalCollapse.Proofs.RrChainD.AmbientRectangleUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-G source realization (Definition 6.2, STRIP2-CLOSE §4.6).
A reference strip solution and a development with the same prescribed
characteristic data agree on the part already covered by the development.
Only backward rectangles of covered points are used; full-strip coverage
is not assumed. Radius positivity is needed only on the covered part,
and the derivative signs are read from the reference solution. -/
theorem strip2G_coveredRectangle_sourceIdentification
    {P Q : Set (ℝ × ℝ)} {uIn t VEnd VTop Λ : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hV : VEnd < VTop)
    (hP : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ Q Ω' r' φ')
    (hRP : (Icc uIn t ×ˢ Icc VEnd VTop) ⊆ P)
    (hOutQ : ∀ V ∈ Icc VEnd VTop, (t,V) ∈ Q)
    (hInQ : ∀ u ∈ Icc uIn t, (u,VEnd) ∈ Q)
    (hPast : ∀ p ∈ Q ∩ (Icc uIn t ×ˢ Icc VEnd VTop),
      Icc p.1 t ×ˢ Icc VEnd p.2 ⊆ Q)
    (hrPos : ∀ p ∈ Q ∩ (Icc uIn t ×ˢ Icc VEnd VTop), 0 < r p ∧ 0 < r' p)
    (hOut : ∀ V ∈ Icc VEnd VTop, r (t,V) = r' (t,V) ∧ φ (t,V) = φ' (t,V))
    (hIn : ∀ u ∈ Icc uIn t, r (u,VEnd) = r' (u,VEnd) ∧ φ (u,VEnd) = φ' (u,VEnd))
    (hrV : ∀ V ∈ Icc VEnd VTop, 0 < partialV P r (t,V))
    (hrU : ∀ u ∈ Icc uIn t, partialU P r (u,VEnd) < 0)
    (hΩ : Ω (t,VEnd) = Ω' (t,VEnd)) :
    ∀ p ∈ Q ∩ (Icc uIn t ×ˢ Icc VEnd VTop),
      Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  have outP (V : ℝ) (hV' : V ∈ Icc VEnd VTop) : (t,V) ∈ P :=
    hRP ⟨⟨hu.le,le_rfl⟩,hV'⟩
  have inP (u : ℝ) (hu' : u ∈ Icc uIn t) : (u,VEnd) ∈ P :=
    hRP ⟨hu',⟨le_rfl,hV.le⟩⟩
  have outΩ := strip2G_outgoingLapse_unique hV hQ hP hOutQ outP
    (fun V hV' => (hOut V hV').1.symm) (fun V hV' => (hOut V hV').2.symm)
    hrV hΩ.symm
  have inΩ := strip2G_incomingLapse_unique hu hQ hP hInQ inP
    (fun u hu' => (hIn u hu').1.symm) (fun u hu' => (hIn u hu').2.symm)
    hrU hΩ.symm
  intro p hp
  have hpU : p.1 ∈ Icc uIn t := hp.2.1
  have hpV : p.2 ∈ Icc VEnd VTop := hp.2.2
  by_cases huEq : p.1 = t
  · have hpEq : p = (t,p.2) := Prod.ext huEq rfl
    rw [hpEq]
    exact ⟨(outΩ p.2 hpV).symm,(hOut p.2 hpV).1,(hOut p.2 hpV).2⟩
  by_cases hVEq : p.2 = VEnd
  · have hpEq : p = (p.1,VEnd) := Prod.ext rfl hVEq
    rw [hpEq]
    exact ⟨(inΩ p.1 hpU).symm,(hIn p.1 hpU).1,(hIn p.1 hpU).2⟩
  have huLt : p.1 < t := lt_of_le_of_ne hpU.2 huEq
  have hVLt : VEnd < p.2 := lt_of_le_of_ne hpV.1 (Ne.symm hVEq)
  have hRect : Icc p.1 t ×ˢ Icc VEnd p.2 ⊆ (Icc uIn t ×ˢ Icc VEnd VTop) := by
    intro x hx
    exact ⟨⟨hpU.1.trans hx.1.1,hx.1.2⟩,⟨hx.2.1,hx.2.2.trans hpV.2⟩⟩
  have hLocal := strip2G_ambientRectangle_sourceUniqueness huLt hVLt hQ hP
    (hPast p hp) (fun x hx => hRP (hRect hx))
    (fun x hx => ⟨(hrPos x ⟨hPast p hp hx,hRect hx⟩).2,
      (hrPos x ⟨hPast p hp hx,hRect hx⟩).1⟩)
    (fun V hV' =>
      ⟨(hOut V ⟨hV'.1,hV'.2.trans hpV.2⟩).1.symm,
        (hOut V ⟨hV'.1,hV'.2.trans hpV.2⟩).2.symm⟩)
    (fun u hu' =>
      ⟨(hIn u ⟨hpU.1.trans hu'.1,hu'.2⟩).1.symm,
        (hIn u ⟨hpU.1.trans hu'.1,hu'.2⟩).2.symm⟩)
    (fun V hV' => hrV V ⟨hV'.1,hV'.2.trans hpV.2⟩)
    (fun u hu' => hrU u ⟨hpU.1.trans hu'.1,hu'.2⟩) hΩ.symm
    p ⟨⟨le_rfl,hpU.2⟩,⟨hpV.1,le_rfl⟩⟩
  exact ⟨hLocal.1.symm,hLocal.2.1.symm,hLocal.2.2.symm⟩

end CriticalCollapse.RrChainD
