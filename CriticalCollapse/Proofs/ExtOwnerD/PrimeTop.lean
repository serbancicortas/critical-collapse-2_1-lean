module

public import CriticalCollapse.Proofs.ExtOwnerD.TopBounds
public import CriticalCollapse.Proofs.ExtOwnerD.ClassThree
public import CriticalCollapse.Proofs.ExtOwnerD.NormalDomain

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Geom LocRi191 C3xCont212

/-- Graph node P52P-TOP:
qualitative class-three data on both edges and outgoing L4 give the class-three
solution and all four quantitative top bounds, conditional on the COMPLETE
k=2 P52P predecessor output E/A/P1–P5/BS3/N. No clause of that predecessor
is dropped from its named hypothesis. The uniform C_T is chosen before
all data, domains and solutions, from the predecessor's uniform C_P. -/
theorem p52pTop_of_inputs (Λ β δ₁ δ₂ C_H C_L C_P : ℝ)
    (hΛ : Λ < 0) (hβ : 1 ≤ β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ C_T : ℝ, 0 < C_T ∧
    ∀ (a b T : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ), b < 0 →
    ∀ _hdata : RectangleData 3 a b 0 T XB XL,
    ∀ d : BackwardDevelopment 2 Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2),
    let D := d.domain
    let ω := fun p => Real.log (d.lapse p)
    let c := fun j u => ((partialV D)^[j] d.scalar) (u,0)
    let ψ := fun p => d.scalar p-Ren227.taylorVPart 2 c 0 p
    (hP52P :
      (IsMaximalBackwardDevelopment d ∧ D=kR a b 0 T ∧
        IsDoubleNullSolution 2 Λ (kR a b 0 T) d.lapse d.radius d.scalar ∧
        ∀ p ∈ kR a b 0 T, 0 < d.lapse p) ∧
      (∀ p ∈ D, ∀ i ≤ 1,
        |((partialV D)^[i+1] d.radius) p-((partialV D)^[i+1] d.radius) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
        |((partialV D)^[i] ω) p-((partialV D)^[i] ω) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
        P5a288.exteriorFluxU D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
        P5a288.exteriorEnergyV D ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) ∧
      (∀ p ∈ D,
        ((2*C_H)⁻¹*|p.1|^(β+1) ≤ partialV D d.radius p ∧
          partialV D d.radius p ≤ 2*C_H*|p.1|^(β+1)) ∧
        ((2*C_H)⁻¹*|p.1| ≤ d.radius p ∧ d.radius p ≤ 2*C_H*|p.1|) ∧
        ((2*C_H)⁻¹ ≤ -partialU D d.radius p ∧ -partialU D d.radius p ≤ 2*C_H) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV D)^[m] d.radius) p| ≤ C_P*|p.1|^((m:ℝ)*β+1)) ∧
        (∀ i ≤ 1, |((partialV D)^[i] d.radius) p-((partialV D)^[i] d.radius) (p.1,0)| ≤
          C_P*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
        ((2*C_H)⁻¹*|p.1|^(β-1) ≤ d.lapse p ∧ d.lapse p ≤ 2*C_H*|p.1|^(β-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] ω) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] d.scalar) p| ≤ C_P*|p.1|^((j:ℝ)*β)) ∧
        |partialU D d.scalar p| ≤ C_P*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] d.scalar) p-
            partialU D ((partialV D)^[i] d.scalar) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] d.radius) p-
            partialU D ((partialV D)^[i] d.radius) (p.1,0)| ≤ C_P*p.2*|p.1|^(((i:ℝ)+1)*β))) ∧
      (∀ G : Set (ℝ × ℝ), IsBPast (kR a b 0 T) G → G ⊆ D →
        (∀ p ∈ G, ∀ i ≤ 1,
          |((partialV D)^[i+1] d.radius) p-((partialV D)^[i+1] d.radius) (p.1,0)| ≤
            p.2*|p.1|^(((i:ℝ)+1)*β+1+δ₁) ∧
          |((partialV D)^[i] ω) p-((partialV D)^[i] ω) (p.1,0)| ≤
            p.2*|p.1|^((i:ℝ)*β+δ₂) ∧
          P5a288.exteriorFluxU D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β) ∧
          P5a288.exteriorEnergyV D ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*β)) →
        ∀ p ∈ G, (2*C_H)⁻¹*|b| ≤ d.radius p ∧
          (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D d.radius p ∧ d.lapse p ≤ 2*C_H) ∧
      (∀ i ≤ 1,
        ContinuousOn (P5a288.exteriorQ1 D D d.radius d.radius β δ₁ i) D ∧
        ContinuousOn (P5a288.exteriorQ2 D D d.lapse d.lapse β δ₂ i) D ∧
        ContinuousOn (P5a288.exteriorQ3 D ψ b β i) D ∧
        ContinuousOn (P5a288.exteriorQ4 D ψ b β i) D) ∧
      (∀ p ∈ D, ∃ C : ℝ, 0 < C ∧
        ∀ q ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV D)^[2] ψ) q| ≤ C*q.2)) →
    (∀ V ∈ Icc 0 T,
      |iteratedDerivWithin 3 (fun V => (XL V).2.2) (Icc 0 T) V| ≤ C_L*|b|^(3*β) ∧
      |iteratedDerivWithin 3 (fun V => (XL V).2.1) (Icc 0 T) V| ≤ C_L*|b|^(3*β)) →
    IsDoubleNullSolution 3 Λ (kR a b 0 T) d.lapse d.radius d.scalar ∧
    ∀ p ∈ kR a b 0 T,
      |((partialV (kR a b 0 T))^[3] d.scalar) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV (kR a b 0 T))^[3] ω) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV (kR a b 0 T))^[4] d.radius) p| ≤ C_T*|p.1|^(4*β+1) ∧
      |Cm232.mixedV (Icc a b) (kR a b 0 T) 2 d.scalar p| ≤ C_T*|p.1|^(2*β-1) := by
  let C := 1+2*C_H+|C_P|
  have hC : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg C_P]
  have hCp : 0 < C := by linarith
  have h2C : 2*C_H ≤ C := by dsimp [C]; linarith [abs_nonneg C_P]
  have hPC : C_P ≤ C := by dsimp [C]; linarith [le_abs_self C_P]
  have hInv : C⁻¹ ≤ (2*C_H)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2*C_H) h2C
  obtain ⟨C_T,hCT,hTop⟩ := p52pTop_bounds_of_lower_rows Λ β C C_L hβ hC (by linarith)
  refine ⟨C_T,hCT,?_⟩
  intro a b T XB XL hb hdata d
  dsimp only
  intro hP hL4
  obtain ⟨hE,hA,hP,hBS3,_hN,_hLocal⟩ := hP
  have hfull := hE.2.1
  let K := kR a b 0 T
  let D := d.domain
  have hKD : K ⊆ d.domain := by rw [hfull]
  have hBP : IsBPast K K := ⟨Subset.rfl,by intro p hp q hq _; exact hq⟩
  have hr0 : 0 < (2*C_H)⁻¹*|b| := mul_pos (inv_pos.mpr (by positivity)) (abs_pos.mpr hb.ne)
  have hbound : ∀ p ∈ K, (2*C_H)⁻¹*|b| ≤ d.radius p ∧ d.lapse p ≤ 2*C_H := by
    have hh := hBS3 K hBP hKD (by
      intro p hp i hi
      obtain ⟨h1,h2,h3,h4⟩ := hA p (hKD hp) i hi
      have hV : 0 ≤ p.2 := hp.2.1
      refine ⟨h1.trans ?_,h2.trans ?_,h3.trans ?_,h4.trans ?_⟩ <;> nlinarith [Real.rpow_nonneg (abs_nonneg p.1) (((i:ℝ)+1)*β+1+δ₁),
        Real.rpow_nonneg (abs_nonneg p.1) ((i:ℝ)*β+δ₂),
        Real.rpow_nonneg (abs_nonneg p.1) (2*((i:ℝ)+1)*β)])
    intro p hp
    exact ⟨(hh p hp).1,(hh p hp).2.2⟩
  have hs3 := higher_class_of_bounded_full_development hdata hΛ d hfull hr0 hbound
  refine ⟨hs3,?_⟩
  apply hTop a b T d.lapse d.radius d.scalar hdata.u_lt hb hdata.xi_lt hs3
  · intro u hu V hV
    have hp : (u,V) ∈ d.domain := hKD ⟨hu,hV⟩
    obtain ⟨hRv,hr,hU,hR,_hRi,hΩ,hω,hφ,hφU,_hmi,_hmr⟩ := hP (u,V) hp
    simp only [hfull] at hRv hr hU hR hΩ hω hφ hφU
    refine ⟨hφU.trans (mul_le_mul_of_nonneg_right hPC (by positivity)),
      ?_,?_,?_,?_,?_,?_,?_⟩
    · intro j hj hj2
      exact (hφ j hj hj2).trans (mul_le_mul_of_nonneg_right hPC (by positivity))
    · exact ⟨(mul_le_mul_of_nonneg_right hInv (abs_nonneg u)).trans hr.1,
        hr.2.trans (mul_le_mul_of_nonneg_right h2C (abs_nonneg u))⟩
    · exact ⟨hInv.trans hU.1,hU.2.trans h2C⟩
    · exact ⟨(mul_le_mul_of_nonneg_right hInv (by positivity)).trans hRv.1,
        hRv.2.trans (mul_le_mul_of_nonneg_right h2C (by positivity))⟩
    · intro i hi hi3
      exact (hR i (by omega) hi3).trans (mul_le_mul_of_nonneg_right hPC (by positivity))
    · exact ⟨(mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩ.1,
        hΩ.2.trans (mul_le_mul_of_nonneg_right h2C (by positivity))⟩
    · intro j hj hj2
      exact (hω j hj hj2).trans (mul_le_mul_of_nonneg_right hPC (by positivity))
  · intro V hV
    have hJU := uniqueDiffOn_Icc hdata.xi_lt
    have htrace : ∀ s ∈ Icc 0 T, (b,s) ∈ K := fun s hs => ⟨⟨hdata.u_lt.le,le_rfl⟩,hs⟩
    have hfield : EqOn (fun s => d.scalar (b,s)) (fun s => (XL s).2.2) (Icc 0 T) := by
      intro s hs
      have he := d.data.2.2 (show (b,s) ∈ dataR a b 0 T from Or.inl ⟨rfl,hs⟩)
      simpa [rectangleDatum] using he
    have hlog : EqOn (fun s => Real.log (d.lapse (b,s))) (fun s => (XL s).2.1) (Icc 0 T) := by
      intro s hs
      have he := d.data.1 (show (b,s) ∈ dataR a b 0 T from Or.inl ⟨rfl,hs⟩)
      have he' : d.lapse (b,s) = Real.exp ((XL s).2.1) := by simpa [rectangleDatum] using he
      change Real.log (d.lapse (b,s)) = (XL s).2.1
      rw [he',Real.log_exp]
    have hωc : ContDiffOn ℝ 3 (fun p => Real.log (d.lapse p)) K :=
      hs3.2.2.1.log (fun p hp => (hs3.2.2.2.2.2.1 p hp).ne')
    constructor
    · change |((partialV (kR a b 0 T))^[3] d.scalar) (b,V)| ≤ _
      rw [Bt233.iterate_partialV_trace hJU hs3.2.1 htrace 3 hs3.2.2.2.2.1 V hV,
        iteratedDerivWithin_congr hfield hV]
      exact (hL4 V hV).1
    · change |((partialV (kR a b 0 T))^[3] (fun p => Real.log (d.lapse p))) (b,V)| ≤ _
      rw [Bt233.iterate_partialV_trace hJU hs3.2.1 htrace 3 hωc V hV,
        iteratedDerivWithin_congr hlog hV]
      exact (hL4 V hV).2

end CriticalCollapse.ExtOwnerD
