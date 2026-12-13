module

public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.P5a288
open Set

/--: Q1_i, including the prescribed continuous
extension at V=0. The denominator is exactly the A1 weight at L2048. -/
noncomputable def exteriorQ1 (B D : Set (ℝ × ℝ)) (r ra : ℝ × ℝ → ℝ)
    (w δ₁ : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then
    |((partialV B)^[i+2] r) (p.1,0)| / |p.1|^(((i:ℝ)+1)*w+1+δ₁)
  else |((partialV D)^[i+1] ra) p-((partialV B)^[i+1] r) (p.1,0)| /
    (p.2*|p.1|^(((i:ℝ)+1)*w+1+δ₁))

/--: Q2_i, including its V=0 extension; this is the
A2 weight at L2049, with index iw+delta_2 rather than (i+1)w+delta_2. -/
noncomputable def exteriorQ2 (B D : Set (ℝ × ℝ)) (Ω Ωa : ℝ × ℝ → ℝ)
    (w δ₂ : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then
    |((partialV B)^[i+1] (fun q => Real.log (Ω q))) (p.1,0)| /
      |p.1|^((i:ℝ)*w+δ₂)
  else |((partialV D)^[i] (fun q => Real.log (Ωa q))) p-
    ((partialV B)^[i] (fun q => Real.log (Ω q))) (p.1,0)| /
      (p.2*|p.1|^((i:ℝ)*w+δ₂))

/--: Q3_i is A3 divided by V² times its source
weight; its source continuous value at V=0 is zero. -/
noncomputable def exteriorQ3 (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (b w : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else exteriorFluxU D ψ b i p /
    (p.2^2*|p.1|^(2*((i:ℝ)+1)*w))

/--: Q4_i is A4 divided by V² times its source
weight; the value at V=0 is zero also at top order. Continuity at top
order is the unlanded N52 obligation, and is not asserted by this definition. -/
noncomputable def exteriorQ4 (D : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
    (b w : ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then 0 else exteriorEnergyV D ψ b i p /
    (p.2^2*|p.1|^(2*((i:ℝ)+1)*w))

/-- Graph node P52G-CONT (P52-GAPS L143–156): away from V=0, the four
normalized bounds are exactly the four source bootstrap inequalities.
Every denominator is strictly positive on the exterior rectangle. -/
theorem normalizedBounds_iff_bootstrap
    (B D : Set (ℝ × ℝ)) (r ra Ω Ωa ψ : ℝ × ℝ → ℝ)
    (b w δ₁ δ₂ C u V : ℝ) (i : ℕ) (hu : 0 < |u|) (hV : 0 < V) :
    (exteriorQ1 B D r ra w δ₁ i (u,V) ≤ C ∧
      exteriorQ2 B D Ω Ωa w δ₂ i (u,V) ≤ C ∧
      exteriorQ3 D ψ b w i (u,V) ≤ C ∧ exteriorQ4 D ψ b w i (u,V) ≤ C) ↔
    (|((partialV D)^[i+1] ra) (u,V)-((partialV B)^[i+1] r) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ωa p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ C*V*|u|^((i:ℝ)*w+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ C*V^2*|u|^(2*((i:ℝ)+1)*w)) := by
  simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,
    ite_eq_right hV.ne']
  rw [div_le_iff₀ (by positivity : 0 < V*|u|^(((i:ℝ)+1)*w+1+δ₁)),
    div_le_iff₀ (by positivity : 0 < V*|u|^((i:ℝ)*w+δ₂)),
    div_le_iff₀ (by positivity : 0 < V^2*|u|^(2*((i:ℝ)+1)*w)),
    div_le_iff₀ (by positivity : 0 < V^2*|u|^(2*((i:ℝ)+1)*w))]
  simp only [mul_assoc]

/-- Graph node P52G-CONT: the corner values of
Q1 and Q2 are bounded by one half after a single background-dependent
threshold is fixed. Q3 and Q4 have their prescribed zero values. The
threshold precedes epsilon and every derivative index. -/
theorem normalized_corner_smallness {w δ₁ δ₂ C_H : ℝ}
    (hδ₁ : δ₁ < w) (hδ₂ : δ₂ < w) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ i : ℕ,
      ∀ (B D : Set (ℝ × ℝ)) (r ra Ω Ωa ψ : ℝ × ℝ → ℝ),
      |((partialV B)^[i+2] r) (-ε,0)| ≤ C_H*ε^(((i:ℝ)+2)*w+1) →
      |((partialV B)^[i+1] (fun p => Real.log (Ω p))) (-ε,0)| ≤
        C_H*ε^(((i:ℝ)+1)*w) →
      exteriorQ1 B D r ra w δ₁ i (-ε,0) ≤ 1/2 ∧
      exteriorQ2 B D Ω Ωa w δ₂ i (-ε,0) ≤ 1/2 ∧
      exteriorQ3 D ψ (-ε) w i (-ε,0) = 0 ∧ exteriorQ4 D ψ (-ε) w i (-ε,0) = 0 := by
  obtain ⟨U₁,hU₁,hU₁1,hs₁⟩ := Bt233.bootstrap_increment_absorption (C := C_H) hδ₁
  obtain ⟨U₂,hU₂,_,hs₂⟩ := Bt233.bootstrap_increment_absorption (C := C_H) hδ₂
  refine ⟨min U₁ U₂,lt_min hU₁ hU₂,(min_le_left _ _).trans hU₁1,?_⟩
  intro ε hε hεU i B D r ra Ω Ωa ψ hr hΩ
  have hh₁ := hs₁ ε hε (hεU.trans (min_le_left _ _)) (((i:ℝ)+1)*w+1) 1
    (((partialV B)^[i+2] r) (-ε,0)) zero_le_one (by convert hr using 1; ring)
  have hh₂ := hs₂ ε hε (hεU.trans (min_le_right _ _)) ((i:ℝ)*w) 1
    (((partialV B)^[i+1] (fun p => Real.log (Ω p))) (-ε,0)) zero_le_one
    (by convert hΩ using 1; ring)
  simp only [mul_one] at hh₁ hh₂
  simp only [exteriorQ1,exteriorQ2,exteriorQ3,exteriorQ4,
    abs_neg,abs_of_pos hε]
  exact ⟨(div_le_iff₀ (by positivity)).mpr hh₁,
    (div_le_iff₀ (by positivity)).mpr hh₂,rfl,rfl⟩

end CriticalCollapse.P5a288
