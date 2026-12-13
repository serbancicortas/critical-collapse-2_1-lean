module

public import CriticalCollapse.Proofs.P5a288.Energies
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralPreliminary
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralLog
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralScalarTop
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralThreshold
public import CriticalCollapse.Proofs.ExtOwnerD.SolutionMix
public import CriticalCollapse.Proofs.ExtOwnerA.MixedIncrement
public import CriticalCollapse.Proofs.ExtOwnerA.PureIntegral
public import CriticalCollapse.Proofs.ExtOwnerB.Lapse
public import CriticalCollapse.Proofs.ExtOwnerB.Radius

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P5a288

/-- Graph node P52P, pointwise step: the complete P1–P5 estimates follow from the source B1–B7,
L1,L5 and bootstrap bounds. The coefficient and cutoff precede every
endpoint, width and field. Neither outgoing Taylor data nor an auxiliary
radius gauge is assumed. -/
theorem generalized_pointwise_estimates (k : ℕ) (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hk : 2 ≤ k) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ C_P U : ℝ, 0 < C_P ∧ 0 < U ∧ U ≤ 1 ∧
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
    (∀ V ∈ Icc 0 T, |((partialV D)^[k] (fun p => Real.log (Ω p))) (b,V)| ≤ C_L*|b|^((k:ℝ)*β)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*β+1+δ₁) ∧
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ V*|u|^((i:ℝ)*β+δ₂) ∧
      exteriorFluxU D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) ∧
      exteriorEnergyV D ψ b i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*β)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      ((2*C_H)⁻¹*|u|^(β+1) ≤ partialV D r (u,V) ∧ partialV D r (u,V) ≤ 2*C_H*|u|^(β+1)) ∧
      ((2*C_H)⁻¹*|u| ≤ r (u,V) ∧ r (u,V) ≤ 2*C_H*|u|) ∧
      ((2*C_H)⁻¹ ≤ -partialU D r (u,V) ∧ -partialU D r (u,V) ≤ 2*C_H) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ k+1 → |((partialV D)^[m] r) (u,V)| ≤ C_P*|u|^((m:ℝ)*β+1)) ∧
      (∀ i ≤ k-1, |((partialV D)^[i] r) (u,V)-((partialV D)^[i] r) (u,0)| ≤ C_P*V*|u|^(((i:ℝ)+1)*β+1)) ∧
      ((2*C_H)⁻¹*|u|^(β-1) ≤ Ω (u,V) ∧ Ω (u,V) ≤ 2*C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ C_P*|u|^((j:ℝ)*β)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) (u,V)| ≤ C_P*|u|^((j:ℝ)*β)) ∧
      |partialU D φ (u,V)| ≤ C_P*|u|⁻¹ ∧
      (∀ i ≤ k-1, |partialU D ((partialV D)^[i] φ) (u,V)-partialU D ((partialV D)^[i] φ) (u,0)| ≤ C_P*V*|u|^(((i:ℝ)+1)*β-1)) ∧
      (∀ i ≤ k-1, |partialU D ((partialV D)^[i] r) (u,V)-partialU D ((partialV D)^[i] r) (u,0)| ≤ C_P*V*|u|^(((i:ℝ)+1)*β)) := by
  obtain ⟨Kr,hKr,hpre⟩ := generalized_preliminary k Λ β C_H hk hCH
  obtain ⟨H,hH,hboundary⟩ := p52pMix_on_positive_solution k Λ β C_H hCH
  let R := 2*C_H
  let C := R+H+Kr+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hKC : Kr ≤ C := by dsimp [C]; linarith
  have hHKC : H+Kr ≤ C := by dsimp [C]; linarith
  obtain ⟨L,hL,hlogs⟩ := generalized_radius_log_coefficients k C R hC hR
  let Clow := 2+(k+1)*C_H
  let P := C_H+Clow+((k+1)*C_H+2)+1
  have hClow : 0 ≤ Clow := by dsimp [Clow]; positivity
  have hP : 0 ≤ P := by dsimp [P]; linarith [show 0 ≤ (k+1:ℝ)*C_H by positivity]
  have hCHClow : C_H+Clow ≤ P := by dsimp [P]; linarith [show 0 ≤ (k+1:ℝ)*C_H by positivity]
  have hIntP : (k+1)*C_H+1+1 ≤ P := by dsimp [P]; linarith
  obtain ⟨Cd,hCd,hmixedInc⟩ := ExtOwnerA.scalar_mixed_increments_of_coefficients k β L P C_H hk
    (by linarith) hL.le hP (by linarith)
  let Qs := H+Cd+1
  have hQs : 0 ≤ Qs := by dsimp [Qs]; positivity
  have hHCdQs : H+Cd ≤ Qs := by dsimp [Qs]; linarith
  obtain ⟨Ct,hCt,htop⟩ := generalized_scalar_top k β L P Qs (C_H+C_L) R
    hk hβ hL.le hP hQs (by linarith) hR
  let S := P+Qs+Ct+1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hPS : P ≤ S := by dsimp [S]; linarith
  have hCtS : Ct ≤ S := by dsimp [S]; linarith
  have hQsS : Qs ≤ S := by dsimp [S]; linarith
  obtain ⟨Kl,hKl,hlapse⟩ := ExtOwnerB.lapse_top_bound k R S C_L Λ hR hS
  let Lt := R+|C_L|+Kl+1
  have hLt : 0 ≤ Lt := by dsimp [Lt]; linarith [abs_nonneg C_L]
  have hRLt : R ≤ Lt := by dsimp [Lt]; linarith [abs_nonneg C_L]
  have hKLt : |C_L|+Kl ≤ Lt := by dsimp [Lt]; linarith
  let Cr := (2:ℝ)^(k-1)*Lt*R+(2:ℝ)^(k-1)*R*((2:ℝ)^(k-1)*S*S)
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  let CP := R+Kr+S+Cd+Lt+Cr+1
  have hCP : 0 < CP := by dsimp [CP]; linarith
  have hRCP : R ≤ CP := by dsimp [CP]; linarith
  have hKCP : Kr ≤ CP := by dsimp [CP]; linarith
  have hSCP : S ≤ CP := by dsimp [CP]; linarith
  have hCdCP : Cd ≤ CP := by dsimp [CP]; linarith
  have hLtCP : Lt ≤ CP := by dsimp [CP]; linarith
  have hCrCP : Cr ≤ CP := by dsimp [CP]; linarith
  obtain ⟨U,hU,hU1,hsmall⟩ := generalized_bootstrap_threshold β δ₁ δ₂ C_H C_L Kr 1 1 1 1
    hδ₁ hδ₁₂ hδ₂ hCH
  refine ⟨CP,U,hCP,hU,hU1,?_⟩
  intro a b T Ω r φ hab hb haU hT hT1
  dsimp only
  intro hs hB hL1 hL5 hboot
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
      nlinarith only [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*β))]
    have hi' := hi.trans (show Kr*V*|u|^(((j:ℝ)+1)*β) ≤ Kr*|u|^((j:ℝ)*β) by
      nlinarith only [mul_le_mul_of_nonneg_left hg hKr.le])
    have ht := abs_add_le (partialU D ((partialV D)^[j] r) (u,V)-partialU D ((partialV D)^[j] r) (u,0))
      (partialU D ((partialV D)^[j] r) (u,0))
    rw [sub_add_cancel] at ht
    nlinarith only [ht,hi',hbnd,mul_le_mul_of_nonneg_right hHKC (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*β))]
  have hcoef (u : ℝ) (hu : u ∈ I) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |c j u| ≤ C_H*|u|^((j:ℝ)*β) := (hB u hu).2.1 j hj hjk
  have hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I := by
    intro j hj u hu
    exact Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos hj
      (show (u,0) ∈ D from ⟨hu,h0⟩)
  have hflux (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (i : ℕ) (hi : i ≤ k-1) :
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*β) :=
    (outgoing_flux_le_energyV D ψ hu.2 hV.1 i).trans (hboot u hu V hV i hi).2.2.2
  have hlog := hlogs a b T β r hab hb hT hs.2.2.2.1 hrange
    (fun u hu V hV j _ hjk => ((hp u hu V hV).2.2.2.1 j hjk).trans
      (mul_le_mul_of_nonneg_right hRC (by positivity))) hrmix
  have hDI : D ⊆ I ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have hlow := pointwise_scalarJets_of_flux c hT hT1 (by linarith : 0 ≤ β) (by linarith : 0 ≤ C_H)
    (by norm_num : (0:ℝ) ≤ 1) hs.2.1 hDI (Subset.refl D) hs.2.2.2.2.1 hc hcoef
    (fun _ _ _ _ => rfl) (by simpa only [one_mul] using hflux)
  have hpure := ExtOwnerA.scalar_pure_integral_of_taylor_flux c hT1 (by linarith : 0 ≤ β)
    (by linarith : 0 ≤ C_H) (by norm_num : (0:ℝ) ≤ 1) hs.2.1 hDI (Subset.refl D)
    hs.2.2.2.2.1 hc hcoef (by simpa only [one_mul] using hflux)
  have hscalarLow (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ)
      (hj : 1 ≤ j) (hjk : j ≤ k-1) : |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*β) := by
    have hi := hlow u hu (hx u hu).1 (hx u hu).2.2 V hV j (by omega)
    have hi' : |((partialV D)^[j] φ) (u,V)-c j u| ≤ Clow*V*|u|^(((j:ℝ)+1)*β) := by
      simpa only [Clow,one_add_one_eq_two] using hi
    have hh := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2.2 ⟨hV.1,hV.2.trans hT1⟩
      (by linarith : 0 ≤ β) hClow (hcoef u hu j hj (by omega)) hi'
    exact hh.trans (mul_le_mul_of_nonneg_right hCHClow (by positivity))
  have hinc := hmixedInc a b T Λ Ω r φ hab hb ha1 hT hT1 hs hrpos
    (fun u hu V hV => ⟨(hlog u hu V hV).2,(hlog u hu V hV).1⟩) hscalarLow
    (by
      intro u hu V hV j hj hjk
      exact (hpure u hu (hx u hu).1 (hx u hu).2.2 V hV j hj hjk).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIntP hV.1) (by positivity)))
    (fun u hu => by simpa only [Real.rpow_neg_one] using (hB u hu).1)
  have hmixEq (j : ℕ) (hj : j ≤ k-1) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV I D j φ p = partialU D ((partialV D)^[j] φ) p :=
    Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) hp
  have hscalarMix (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ) (hj : j ≤ k-1) :
      |Cm232.mixedV I D j φ (u,V)| ≤ Qs*|u|^((j:ℝ)*β-1) := by
    have hbase := (hmix u hu).2.1 j (by omega)
    change |Cm232.mixedV I D j φ (u,0)| ≤ _ at hbase
    rw [hmixEq j hj (u,0) ⟨hu,h0⟩] at hbase
    have hh := ExtOwnerB.scalar_mixed_weight (hx u hu).1 (hx u hu).2.2 ⟨hV.1,hV.2.trans hT1⟩
      (by linarith : 0 ≤ β) hCd.le hbase (hinc u hu V hV j hj)
    rw [hmixEq j hj (u,V) ⟨hu,hV⟩]
    exact hh.trans (mul_le_mul_of_nonneg_right hHCdQs (by positivity))
  have htopEdge (V : ℝ) (hV : V ∈ J) : |((partialV D)^[k] φ) (b,V)| ≤ (C_H+C_L)*|b|^((k:ℝ)*β) := by
    have hn := Ren227.iterate_partialV_sub_taylor hDI hs.2.1 hs.2.2.2.2.1 c hc le_rfl
      (show (b,V) ∈ D from ⟨⟨hab.le,le_rfl⟩,hV⟩)
    dsimp only at hn
    rw [Cm232.taylorVPart_shifted k _ le_rfl] at hn
    simp only [Nat.sub_self,zero_add,Finset.sum_range_one,Nat.add_zero,Nat.cast_one,Nat.factorial_zero,pow_zero,div_one,mul_one] at hn
    have hi := hL1 V hV k (by omega) le_rfl
    simp only [Nat.add_sub_cancel_left,pow_one] at hi
    rw [hn] at hi
    have hbi := hx b ⟨hab.le,le_rfl⟩
    have hg : V*|b|^(((k:ℝ)+1)*β) ≤ |b|^((k:ℝ)*β) := by
      have hp := Real.rpow_le_rpow_of_exponent_ge hbi.1 hbi.2.2 (show (k:ℝ)*β ≤ ((k:ℝ)+1)*β by linarith)
      exact (mul_le_mul_of_nonneg_left hp hV.1).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hV.2.trans hT1) (Real.rpow_nonneg (abs_nonneg b) ((k:ℝ)*β)))
    have hbnd := hcoef b ⟨hab.le,le_rfl⟩ k (by omega) le_rfl
    have ht := abs_add_le (((partialV D)^[k] φ) (b,V)-c k b) (c k b)
    rw [sub_add_cancel] at ht
    nlinarith only [ht,hi,hbnd,mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ C_L)]
  have ht := htop a b T Λ Ω r φ hab hb hT hs hrange
    (fun u hu V hV => ⟨(hlog u hu V hV).1,(hlog u hu V hV).2⟩) hscalarLow hscalarMix htopEdge
  have hscalar (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ)
      (hj : 1 ≤ j) (hjk : j ≤ k) : |((partialV D)^[j] φ) (u,V)| ≤ S*|u|^((j:ℝ)*β) := by
    by_cases he : j=k
    · subst j
      exact (ht u hu V hV).2.trans (mul_le_mul_of_nonneg_right hCtS (by positivity))
    · exact (hscalarLow u hu V hV j hj (by omega)).trans (mul_le_mul_of_nonneg_right hPS (by positivity))
  have hscalarU (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] φ) (u,V)| ≤ S*|u|^((j:ℝ)*β-1) := by
    rw [← hmixEq j hj (u,V) ⟨hu,hV⟩]
    exact (hscalarMix u hu V hV j hj).trans (mul_le_mul_of_nonneg_right hQsS (by positivity))
  have hkw : 1 ≤ (k:ℝ)*β := by
    have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hkR,hβ,mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg k)]
  have htl := hlapse a (-b) T β Ω r φ (by linarith) (by simpa only [neg_neg] using hab) hT hkw
  simp only [neg_neg] at htl
  have htl' := htl hs hrpos (fun u hu V hV => (hp u hu V hV).2.2.1.2)
    (fun u hu V hV j hj hjk => (hp u hu V hV).2.2.2.2.1 j hj hjk) hscalar hscalarU
    (by intro V hV; simpa only [← abs_of_neg hb] using hL5 V hV)
  have hlogLapse (u : ℝ) (hu : u ∈ I) (V : ℝ) (hV : V ∈ J) (j : ℕ)
      (hj : 1 ≤ j) (hjk : j ≤ k) :
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ Lt*|u|^((j:ℝ)*β) := by
    by_cases he : j=k
    · subst j
      exact (htl' u hu V hV).trans (mul_le_mul_of_nonneg_right hKLt (by positivity))
    · exact ((hp u hu V hV).2.2.2.2.1 j hj (by omega)).trans (mul_le_mul_of_nonneg_right hRLt (by positivity))
  intro u hu V hV
  refine ⟨(hp u hu V hV).1,(hp u hu V hV).2.1,(hp u hu V hV).2.2.2.2.2.2.2,?_,?_,
    (hp u hu V hV).2.2.1,?_,?_,?_,?_,?_⟩
  · intro j hj hjk
    by_cases he : j=k+1
    · subst j
      have hh := ExtOwnerB.radius_top_bound ordConnected_Icc hJn hs (show (u,V) ∈ D from ⟨hu,hV⟩)
        (hx u hu).1 (hp u hu V hV).2.2.2.1 (hlogLapse u hu V hV) (hscalar u hu V hV)
      change |((partialV D)^[k+1] r) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*β+1) at hh
      simpa only [Nat.cast_add,Nat.cast_one] using hh.trans
        (mul_le_mul_of_nonneg_right hCrCP (Real.rpow_nonneg (abs_nonneg u) (((k:ℝ)+1)*β+1)))
    · exact ((hp u hu V hV).2.2.2.1 j (by omega)).trans (mul_le_mul_of_nonneg_right hRCP (by positivity))
  · intro i hi
    exact ((hp u hu V hV).2.2.2.2.2.1 i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRCP hV.1) (by positivity))
  · intro j hj hjk
    exact (hlogLapse u hu V hV j hj hjk).trans (mul_le_mul_of_nonneg_right hLtCP (by positivity))
  · intro j hj hjk
    exact (hscalar u hu V hV j hj hjk).trans (mul_le_mul_of_nonneg_right hSCP (by positivity))
  · have hh := hscalarU u hu V hV 0 (by omega)
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hSCP (by positivity))
  · intro i hi
    exact (hinc u hu V hV i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdCP hV.1) (by positivity))
  · intro i hi
    exact ((hp u hu V hV).2.2.2.2.2.2.1 i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKCP hV.1) (by positivity))

end CriticalCollapse.ExtOwnerD
