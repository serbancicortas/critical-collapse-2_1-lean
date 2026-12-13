module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.BnChainA

open Set DoubleNull GammaCe Geom LocRi191

/-- On the covered mixed polygon, agreement of the two prescribed radius
and scalar traces fixes the lapse by the normalized outgoing
Raychaudhuri constraint. GT-CONT-U then gives agreement of the complete
solutions. This allows the negative regional estimates and the exterior
assembly to be compared in the same fixed chart (BNASM-CLOSE §§2–3). -/
theorem bnasm_covered_cone_uniqueness {Λ uIn t X : ℝ}
    (hΛ : Λ < 0) (hu : uIn < t) (hX : t < X) :
    let Q := kM uIn t X
    let I := Icc t X
    ∀ {a : ℝ → ℝ} {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ Q Ω₁ r₁ φ₁ →
    IsDoubleNullSolution 3 Λ Q Ω₂ r₂ φ₂ →
    (∀ p ∈ Q, p ∉ centerLine → 0 < r₁ p) →
    (∀ p ∈ Q, p ∉ centerLine → 0 < r₂ p) →
    (∀ p ∈ Q ∩ centerLine, r₁ p = 0 ∧ partialV Q r₁ p = 1/2 ∧ Ω₁ p = 1 ∧ φ₁ p = a p.1) →
    (∀ p ∈ Q ∩ centerLine, r₂ p = 0 ∧ partialV Q r₂ p = 1/2 ∧ Ω₂ p = 1 ∧ φ₂ p = a p.1) →
    (∀ x ∈ I, 0 < partialV Q r₁ (t,x)) →
    (∀ x ∈ I, r₂ (t,x) = r₁ (t,x) ∧ φ₂ (t,x) = φ₁ (t,x)) →
    EqOn Ω₁ Ω₂ Q ∧ EqOn r₁ r₂ Q ∧ EqOn φ₁ φ₂ Q := by
  intro Q I a Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ h₁ h₂ hp₁ hp₂ hc₁ hc₂ hSlope hTrace
  have hCone (x : ℝ) (hx : x ∈ I) : (t,x) ∈ Q := ⟨hu.le,le_rfl,hx.1,hx.2⟩
  have hVertex : (t,t) ∈ Q ∩ centerLine := ⟨hCone t ⟨le_rfl,hX.le⟩,rfl⟩
  let E : NonCollapsingSolutionData t X 0 Λ :=
    { domain := Q
      domainEps := Q
      OmegaSq := Ω₁
      OmegaEpsSq := Ω₂
      radius := r₁
      radiusEps := r₂
      phi := φ₁
      phiEps := φ₂
      hab := hX
      solution := h₁
      solutionEps := h₂
      cone := hCone
      coneEps := hCone
      radius_data := fun x hx => (hTrace x hx).1
      scalar_data := fun x hx => by simpa only [sub_zero,one_mul] using (hTrace x hx).2
      dRadius_pos := hSlope
      Omega_vertex := (hc₁ (t,t) hVertex).2.2.1
      OmegaEps_vertex := (hc₂ (t,t) hVertex).2.2.1
      dRadius_vertex := (hc₁ (t,t) hVertex).2.1 }
  have hL (x : ℝ) (hx : x ∈ I) : Ω₂ (t,x) = Ω₁ (t,x) := by
    have he := gammaFormulaOnCEps_of_solutionData E hx
    have hr : partialV Q r₂ (t,x) = partialV Q r₁ (t,x) := E.dRadius_eq hx
    dsimp [E] at he
    rw [hr] at he
    simp only [sub_zero,one_pow,one_mul,zero_mul,add_zero] at he
    exact (div_left_inj' (hSlope x hx).ne').mp
      (Real.log_injOn_pos
        (div_pos (h₂.2.2.2.2.2.1 _ (hCone x hx)) (hSlope x hx))
        (div_pos (h₁.2.2.2.2.2.1 _ (hCone x hx)) (hSlope x hx)) he)
  have hPast : IsBPast Q Q := ⟨subset_rfl,fun _ _ _ h _ => h⟩
  have hData : dataM uIn t X ⊆ Q := by
    intro p hp
    rcases hp with h | h
    · exact ⟨h.2.1,h.2.2,h.1.le,h.1.symm ▸ h.2.2.trans hX.le⟩
    · exact ⟨h.1.symm ▸ hu.le,h.1.le,h.1.symm ▸ h.2.1,h.2.2⟩
  let d₁ : BackwardDevelopment 3 Λ Q (dataM uIn t X) centerLine a Ω₁ r₁ φ₁ :=
    { domain := Q
      lapse := Ω₁
      radius := r₁
      scalar := φ₁
      sub := subset_rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := hPast
      contains := hData
      solution := h₁
      data := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      positive := hp₁
      centre := hc₁ }
  have hSame (p : ℝ × ℝ) (hp : p ∈ dataM uIn t X) :
      Ω₂ p = Ω₁ p ∧ r₂ p = r₁ p ∧ φ₂ p = φ₁ p := by
    rcases hp with h | h
    · have hc := hc₂ p ⟨hData (Or.inl h),h.1⟩
      have hd := hc₁ p ⟨hData (Or.inl h),h.1⟩
      exact ⟨hc.2.2.1.trans hd.2.2.1.symm,hc.1.trans hd.1.symm,hc.2.2.2.trans hd.2.2.2.symm⟩
    · rcases p with ⟨u,x⟩
      have hu' : u = t := h.1
      subst u
      exact ⟨hL _ h.2,hTrace _ h.2⟩
  let d₂ : BackwardDevelopment 3 Λ Q (dataM uIn t X) centerLine a Ω₁ r₁ φ₁ :=
    { domain := Q
      lapse := Ω₂
      radius := r₂
      scalar := φ₂
      sub := subset_rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := hPast
      contains := hData
      solution := h₂
      data := ⟨fun _ hp => (hSame _ hp).1,fun _ hp => (hSame _ hp).2.1,fun _ hp => (hSame _ hp).2.2⟩
      positive := hp₂
      centre := hc₂ }
  simpa only [d₁,d₂,inter_self] using gtContU_mixed_overlap hΛ d₁ d₂

end CriticalCollapse.BnChainA
