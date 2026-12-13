module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralBootstrapForcing
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralPreliminary
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralEnergy
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralLapse
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralThreshold
public import CriticalCollapse.Proofs.ExtOwnerD.SolutionMix
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P5a288

/-- Graph node P52P, improvement step:
all four half-constant improvements on a classical bootstrap rectangle
follow from the complete B1–B7 and outgoing L1–L2 data. The cutoff
precedes all endpoints, widths and fields; every width up to one is allowed.
This is the analytic BS2 step, with bootstrap assumptions explicit. -/
theorem generalized_bootstrap_improvement (k : ℕ) (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hk : 2 ≤ k) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ U → 0 < T → T ≤ 1 →
    let D := Icc a b ×ˢ Icc 0 T
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a b,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |((partialV D)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(k+1-j)*|b|^(((k:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ (1/2:ℝ)*V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ (1/2:ℝ)*V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ (1/2:ℝ)*V^2*|u|^(2*((i:ℝ)+1)*β)) := by
  obtain ⟨Kr,hKr,hpre⟩ := generalized_preliminary k Λ β C_H hk hCH
  obtain ⟨H,hH,hboundary⟩ := p52pMix_on_positive_solution k Λ β C_H hCH
  let R := 2*C_H
  let C := R+H+Kr+1
  let Hb := H+C_H
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hKC : Kr ≤ C := by dsimp [C]; linarith
  have hHKC : H+Kr ≤ C := by dsimp [C]; linarith
  have hHb : 0 ≤ Hb := by dsimp [Hb]; linarith
  have hHHb : H ≤ Hb := by dsimp [Hb]; linarith
  have hCHb : C_H ≤ Hb := by dsimp [Hb]; linarith
  obtain ⟨L,A,hL,hA,hforcing⟩ := generalized_bootstrap_forcing k C R Hb hC hR hRC hHb
  obtain ⟨Ke,hKe,henergy⟩ := generalized_energy_from_flux k β L Hb A R C_L
    hk hβ hL.le hHb hA.le hR (by linarith)
  obtain ⟨K₂,hK₂,hlapse⟩ := generalized_lapse_from_flux k β Λ Hb C C_L
    hk hβ hHb hC (by linarith)
  obtain ⟨K₁,hK₁,hradius⟩ := generalized_radius_from_flux k β Hb R K₂
    hk (by linarith) hHb (by linarith) hK₂.le
  obtain ⟨U,hU,hU1,hsmall⟩ := generalized_bootstrap_threshold β δ₁ δ₂ C_H C_L Kr Ke Ke K₂ K₁
    hδ₁ hδ₁₂ hδ₂ hCH
  refine ⟨U,hU,hU1,?_⟩
  intro a b T Ω r φ hab hb haU hT hT1
  dsimp only
  intro hs hB hL1 hL2 hboot
  let I := Icc a b
  let J := Icc 0 T
  let D := I ×ˢ J
  let c := fun j u => ((partialV D)^[j] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have h0 : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : J.Nontrivial := ⟨0,h0,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have ha1 : |a| ≤ 1 := haU.trans hU1
  have hx (u : ℝ) (hu : u ∈ I) : 0 < |u| ∧ |u| ≤ U ∧ |u| ≤ 1 := by
    have hua : |u| ≤ |a| := by
      rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)]
      linarith [hu.1]
    exact ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,hua.trans haU,hua.trans ha1⟩
  have hsm (u : ℝ) (hu : u ∈ I) := hsmall |u| (hx u hu).1 (hx u hu).2.1
  have hp := hpre a b T δ₁ δ₂ Ω r φ hab hb ha1 hT hT1 hδ₁ (by linarith) hs hB
    (fun u hu V hV i hi => ⟨(hboot u hu V hV i hi).1,(hboot u hu V hV i hi).2.1⟩)
    (fun u hu => ⟨(hsm u hu).1,(hsm u hu).2.1,(hsm u hu).2.2.1,(hsm u hu).2.2.2.1⟩)
  have hrange (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) :
      |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u| := by
    simpa only [R,div_eq_mul_inv,mul_comm] using (hp u hu V hV).2.1
  have hrpos : ∀ p ∈ D, 0 < r p := fun p h =>
    (div_pos (hx p.1 h.1).1 (by linarith : 0 < R)).trans_le (hrange p.1 h.1 p.2 h.2).1
  have hmix := hboundary I J ordConnected_Icc ordConnected_Icc hIn hJn h0
    (fun u hu => hu.2.trans_lt hb) Ω r φ hs hrpos hB
  have hrmixEq (j : ℕ) (hj : j ≤ k-1) (u : ℝ) (hu : u ∈ I) :
      Cm232.mixedV I D j r (u,0) = partialU D ((partialV D)^[j] r) (u,0) :=
    Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
      (hs.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) ⟨hu,h0⟩
  have hrmix (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*β) := by
    have hbnd := (hmix u hu).1 j (by omega)
    change |Cm232.mixedV I D j r (u,0)| ≤ _ at hbnd
    rw [hrmixEq j hj u hu] at hbnd
    have hi := (hp u hu V hV).2.2.2.2.2.2.1 j hj
    have hg : V*|u|^(((j:ℝ)+1)*β) ≤ |u|^((j:ℝ)*β) := by
      have he : ((j:ℝ)+1)*β = (j:ℝ)*β+β := by ring
      rw [he,Real.rpow_add (hx u hu).1]
      have hpow : |u|^β ≤ 1 := Real.rpow_le_one (hx u hu).1.le (hx u hu).2.2 (by linarith)
      have hh : V*|u|^β ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (hV.2.trans hT1) hpow
          (Real.rpow_nonneg (abs_nonneg u) β) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*β))]
    have hi' := hi.trans (show Kr*V*|u|^(((j:ℝ)+1)*β) ≤ Kr*|u|^((j:ℝ)*β) by
      nlinarith [mul_le_mul_of_nonneg_left hg hKr.le])
    have ht := abs_add_le (partialU D ((partialV D)^[j] r) (u,V)-partialU D ((partialV D)^[j] r) (u,0))
      (partialU D ((partialV D)^[j] r) (u,0))
    rw [sub_add_cancel] at ht
    nlinarith [mul_le_mul_of_nonneg_right hHKC (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*β))]
  have hcoef (u : ℝ) (hu : u ∈ I) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |c j u| ≤ Hb*|u|^((j:ℝ)*β) :=
    ((hB u hu).2.1 j hj hjk).trans (mul_le_mul_of_nonneg_right hCHb (by positivity))
  have hmixφ (u : ℝ) (hu : u ∈ I) (j : ℕ) (hj : j ≤ k) :
      |Cm232.mixedV I D j φ (u,0)| ≤ Hb*|u|^((j:ℝ)*β-1) :=
    ((hmix u hu).2.1 j hj).trans (mul_le_mul_of_nonneg_right hHHb (by positivity))
  have hf := hforcing a b T Λ β δ₁ Ω r φ hab hb ha1 hT hT1 (by linarith) (by linarith) hs hrange
    (fun u hu V hV j hj hjk => ((hp u hu V hV).2.2.2.1 j hjk).trans
      (mul_le_mul_of_nonneg_right hRC (by positivity)))
    (by
      intro u hu V hV
      have hh := (hp u hu V hV).2.2.2.2.2.1 0 (by omega)
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRC hV.1) (by positivity)))
    (by
      intro u hu V hV j hj hjk
      have hh := (hboot u hu V hV (j-1) (by omega)).1
      have he : j-1+1 = j := by omega
      have heR : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
      rw [he,heR] at hh
      exact hh.trans (by
        have hh := mul_le_mul_of_nonneg_right hC (mul_nonneg hV.1 (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*β+1+δ₁)))
        simpa only [one_mul,mul_assoc] using hh))
    hrmix
    (fun u hu V hV j hj => ((hp u hu V hV).2.2.2.2.2.2.1 j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hV.1) (by positivity)))
    hcoef hmixφ
  have hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I := by
    intro j hj u hu
    exact Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos hj (show (u,0) ∈ D from ⟨hu,h0⟩)
  have hdc (u : ℝ) (hu : u ∈ I) (j : ℕ) (hj : j ≤ k) :
      |derivWithin (c j) I u| ≤ Hb*|u|^((j:ℝ)*β-1) := hmixφ u hu j hj
  have hflux (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (i : ℕ) (hi : i ≤ k-1) :
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) :=
    (outgoing_flux_le_energyV D ψ hu.2 hV.1 i).trans (hboot u hu V hV i hi).2.2.2
  have he := henergy a b T Λ δ₁ Ω r φ c hab hb ha1 hT hT1 hδ₁ (by linarith) hs hrange
    (fun u hu V hV => ⟨fun j hj => ((hf.1 u hu V hV).2 j hj).1,
      fun j hj hjk => ((hf.1 u hu V hV).1 j hj hjk).1⟩)
    hc hcoef hdc (fun _ _ _ _ => rfl)
    (by intro V hV; simpa only [Nat.add_sub_cancel_left,pow_one] using hL1 V hV k (by omega) le_rfl)
    hflux hf.2
  have hl := hlapse a b T δ₂ Ω r φ c hab hb ha1 hT hT1 (by linarith) hs
    (fun u hu V hV => ⟨(hrange u hu V hV).1.trans' (div_le_div_of_nonneg_left (abs_nonneg u)
      (by linarith : 0 < R) hRC),(hrange u hu V hV).2.trans (mul_le_mul_of_nonneg_right hRC (abs_nonneg u))⟩)
    (fun u hu V hV j _ hjk => ((hp u hu V hV).2.2.2.1 j hjk).trans
      (mul_le_mul_of_nonneg_right hRC (by positivity)))
    hrmix
    (fun u hu V hV => (hp u hu V hV).2.2.1.2.trans (mul_le_mul_of_nonneg_right hRC (by positivity)))
    (fun u hu V hV j hj hjk => ((hp u hu V hV).2.2.2.2.1 j hj hjk).trans
      (mul_le_mul_of_nonneg_right hRC (by positivity)))
    hc hcoef (fun _ _ _ _ => rfl)
    (fun u hu => by simpa only [Real.rpow_neg_one] using (hB u hu).1.trans (mul_le_mul_of_nonneg_right hCHb (by positivity)))
    hL2 hflux
  have hr := hradius a b T Λ Ω r φ c hab hb ha1 hT hT1 hs
    (fun u hu V hV j hj => (hp u hu V hV).2.2.2.1 j hj)
    (fun u hu V hV j hj hjk => (hp u hu V hV).2.2.2.2.1 j hj hjk)
    hl.1 hc hcoef (fun _ _ _ _ => rfl) hflux
  intro u hu V hV i hi
  have hsmu := hsm u hu
  have hsmA := hsmall |a| (abs_pos.mpr (hab.trans hb).ne) haU
  refine ⟨?_,hl.2 hsmA.2.2.2.2.2.2.1 u hu V hV i hi,?_,?_⟩
  · apply (hr u hu V hV i hi).trans
    have hg : |u|^(((i:ℝ)+2)*β+1) ≤
        |u|^(((i:ℝ)+1)*β+1+δ₁) * |u|^(δ₂-δ₁) := by
      rw [← Real.rpow_add (hx u hu).1]
      exact Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.2 (by linarith)
    have hh := hsmu.2.2.2.2.2.2.2.1
    nlinarith [mul_le_mul_of_nonneg_left hg (mul_nonneg hK₁.le hV.1),
      mul_le_mul_of_nonneg_right hh (mul_nonneg hV.1 (Real.rpow_nonneg (abs_nonneg u) (((i:ℝ)+1)*β+1+δ₁)))]
  · apply energy_absorption hKe.le (hx u hu).1 (le_refl |u|) hV.1 (hV.2.trans hT1) hδ₁.le
      (by simpa only [mul_one] using hsmu.2.2.2.2.2.1)
      (he u hu V hV i hi).2
  · apply energy_absorption hKe.le (hx u hu).1 (le_refl |u|) hV.1 (hV.2.trans hT1)
      (by linarith : 0 ≤ 2*δ₁)
      (by simpa only [mul_one] using hsmu.2.2.2.2.1)
      (he u hu V hV i hi).1

end CriticalCollapse.ExtOwnerD
