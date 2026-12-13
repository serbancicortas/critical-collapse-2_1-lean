module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralThreshold
public import CriticalCollapse.Proofs.BpTheta2.P52PEN
public import CriticalCollapse.Proofs.P5a288.Normalized

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P5a288

/-- Graph node P52P, outgoing edge step:
the general L1 data yield the exact cubic outgoing energy bound on the
degenerate past rectangle at u=b; the incoming energy there is zero. -/
theorem generalized_outgoing_energy {k i : ℕ} {b T V β C_L : ℝ}
    {D : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
    (hb : b < 0) (hb1 : |b| ≤ 1) (hV : 0 ≤ V) (hVT : V ≤ T) (hT1 : T ≤ 1)
    (hβ : 0 ≤ β) (hCL : 0 ≤ C_L) (hi : i < k)
    (hf : ContinuousOn (fun v => ((partialV D)^[i+1] ψ) (b,v)) (Icc 0 T))
    (hL1 : ∀ v ∈ Icc 0 T,
      |((partialV D)^[i+1] ψ) (b,v)| ≤ C_L*v^(k-i)*|b|^(((k:ℝ)+1)*β)) :
    exteriorFluxU D ψ b i (b,V) = 0 ∧
    exteriorEnergyV D ψ b i (b,V) ≤ (C_L^2/3)*V^3*|b|^(2*((i:ℝ)+1)*β+2*β) := by
  constructor
  · simp [exteriorFluxU]
  · have hh := P52PEN2.outgoing_flux_indexed (u := b) le_rfl hb hb1 hV (hVT.trans hT1) hCL hβ hi
      (hf.mono (Icc_subset_Icc le_rfl hVT))
      (fun v hv => hL1 v ⟨hv.1,hv.2.trans hVT⟩)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hV] at hh
    simpa only [exteriorEnergyV,intervalIntegral.integral_same,add_zero] using hh

/-- Graph node P52P, degenerate BS2 edge: outgoing L1–L3 give all four improved bounds on
u=b, after a cutoff fixed before every width and field. -/
theorem generalized_outgoing_improvement (k : ℕ) (β δ₁ δ₂ C_L : ℝ)
    (hk : 1 ≤ k) (hβ : 0 < β) (hδ₁ : δ₁ < β) (hδ₂ : δ₂ < β) (hCL : 0 ≤ C_L) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
    ∀ (b T : ℝ) (D : Set (ℝ × ℝ)) (r Ω ψ : ℝ × ℝ → ℝ),
    b < 0 → |b| ≤ U → 0 < T → T ≤ 1 →
    (∀ i ≤ k-1, ContinuousOn (fun v => ((partialV D)^[i+1] ψ) (b,v)) (Icc 0 T)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] ψ) (b,V)| ≤ C_L*V^(k-i)*|b|^(((k:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (b,V)-((partialV D)^[i+1] r) (b,0)| ≤
        C_L*V*|b|^(((i:ℝ)+2)*β+1)) →
    ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (b,V)-((partialV D)^[i+1] r) (b,0)| ≤
        (1/2:ℝ)*V*|b|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤
          (1/2:ℝ)*V*|b|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (b,V) ≤ (1/2:ℝ)*V^2*|b|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (b,V) ≤ (1/2:ℝ)*V^2*|b|^(2*((i:ℝ)+1)*β) := by
  let A : Fin 3 → ℝ := ![C_L,C_L,C_L^2/3]
  let θ : Fin 3 → ℝ := ![β-δ₁,β-δ₂,2*β]
  let B : Fin 3 → ℝ := fun _ => 1/2
  obtain ⟨U,hU,hU1,hsmall⟩ := finite_power_threshold A θ B
    (by intro j; fin_cases j <;> dsimp [θ] <;> linarith)
    (by intro j; norm_num [B])
  refine ⟨U,hU,hU1,?_⟩
  intro b T D r Ω ψ hb hbU hT hT1 hf hL1 hL2 hL3 V hV i hi
  have hx : 0 < |b| := abs_pos.mpr hb.ne
  have hs := hsmall |b| hx hbU
  have hs1 : C_L*|b|^(β-δ₁) ≤ 1/2 := by simpa [A,θ,B] using hs 0
  have hs2 : C_L*|b|^(β-δ₂) ≤ 1/2 := by simpa [A,θ,B] using hs 1
  have hs4 : (C_L^2/3)*|b|^(2*β) ≤ 1/2 := by simpa [A,θ,B] using hs 2
  obtain ⟨hflux,henergy⟩ := generalized_outgoing_energy hb (hbU.trans hU1) hV.1 hV.2 hT1 hβ.le hCL
    (show i < k by omega) (hf i hi) (fun v hv => hL1 v hv i hi)
  refine ⟨?_,p5impA2_absorption hx hV.1 hs2 (hL2 V hV i hi),?_,?_⟩
  · apply increment_absorption hx hV.1 hs1
    convert hL3 V hV i hi using 1
    congr 2
    ring
  · rw [hflux]
    exact mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg V)) (by positivity)
  · exact energy_absorption (by positivity : 0 ≤ C_L^2/3) hx le_rfl hV.1 (hV.2.trans hT1)
      (by linarith : 0 ≤ 2*β) (by simpa only [mul_one] using hs4) henergy

end CriticalCollapse.ExtOwnerD
