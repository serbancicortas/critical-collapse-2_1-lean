module

public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryAlgebra
public import CriticalCollapse.Proofs.ExtOwnerD.BoundaryExponential
public import CriticalCollapse.Proofs.ExtOwnerC.WaveJetBound

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-MIX: all three
boundary mixed rows follow from the complete B1–B7 data and the restricted
commuted equations. The scalar equation is written without division by r;
this is the Leibniz expansion of m-phi. The coefficient precedes the
rectangle, fields and boundary point. No interior weighted estimate occurs. -/
theorem p52pMix (k : ℕ) (Λ β C_H : ℝ) (hC : 1 ≤ C_H) :
    ∃ H₁ : ℝ, 0 < H₁ ∧
    ∀ (I J : Set ℝ), I.OrdConnected → J.OrdConnected →
    I.Nontrivial → J.Nontrivial → (0:ℝ) ∈ J →
    (∀ u ∈ I, u < 0) → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ →
    let D := I ×ˢ J
    let jet := fun f i u => ((partialV D)^[i] f) (u,0)
    let mix := fun f i u => Cm232.mixedV I D i f (u,0)
    (∀ u ∈ I,
      |partialU D φ (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |jet φ j u| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ k+1 → |jet r i u| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |jet (fun p => Real.log (Ω2 p)) j u| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ u ∈ I,
      (∀ i ≤ k, mix r (i+1) u =
        (Λ/2)*Bnc04b.auxiliaryJetProduct i (fun j => jet Ω2 j u) (fun j => jet r j u)) ∧
      (∀ i, i+1 ≤ k →
        2*Bnc04b.auxiliaryJetProduct i (fun j => jet r j u) (fun j => mix φ (j+1) u) =
          -Bnc04b.auxiliaryJetProduct i (fun j => mix r j u) (fun j => jet φ (j+1) u) -
            Bnc04b.auxiliaryJetProduct i (fun j => jet r (j+1) u) (fun j => mix φ j u)) ∧
      (∀ i, i+1 ≤ k → mix (fun p => Real.log (Ω2 p)) (i+1) u =
        -Bnc04b.auxiliaryJetProduct i (fun j => mix φ j u) (fun j => jet φ (j+1) u) +
          (Λ/2)*jet Ω2 i u)) →
    ∀ u ∈ I,
      (∀ i ≤ k+1, |mix r i u| ≤ H₁*|u|^((i:ℝ)*β)) ∧
      (∀ j ≤ k, |mix φ j u| ≤ H₁*|u|^((j:ℝ)*β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |mix (fun p => Real.log (Ω2 p)) j u| ≤ H₁*|u|^((j:ℝ)*β-1)) := by
  have hCp : 0 < C_H := by linarith
  obtain ⟨A,hA,hExp⟩ := boundary_exponential_jets k C_H C_H hCp hCp.le
  let R := C_H+(|Λ|/2)*(2:ℝ)^k*A*C_H
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨Q,hQ,hScalar⟩ := boundary_scalar_sequence_bound k C_H R hC hR.le
  let T := (2:ℝ)^k*Q*C_H+|Λ|/2*A
  let H := R+Q+T+1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hRH : R ≤ H := by dsimp [H]; linarith
  have hQH : Q ≤ H := by dsimp [H]; linarith
  have hTH : T ≤ H := by dsimp [H]; linarith
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro I J hI hJ hIn hJn h0 hneg Ω2 r φ hs
  dsimp only
  intro hB hEq u hu
  let D := I ×ˢ J
  let jet := fun f i => ((partialV D)^[i] f) (u,0)
  let mix := fun f i => Cm232.mixedV I D i f (u,0)
  let x := |u|
  let t := x^β
  have hx : 0 < x := abs_pos.mpr (hneg u hu).ne
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have hp : (u,0) ∈ D := ⟨hu,h0⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hJU := Calc.uniqueDiffOn_of_ordConnected hJ hJn
  have htrace : ∀ V ∈ J, (u,V) ∈ D := fun V hV => ⟨hu,hV⟩
  have hpow (i : ℕ) : t^i = x^((i:ℝ)*β) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  have hscale (i : ℕ) : x*t^i = x^((i:ℝ)*β+1) := by
    rw [hpow,Real.rpow_add hx,Real.rpow_one]; ring
  have hscale' (i : ℕ) : t^i/x = x^((i:ℝ)*β-1) := by
    rw [hpow,Real.rpow_sub hx,Real.rpow_one]
  have hmix0 (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f D) : mix f 0 = partialU D f (u,0) :=
    Cm232.mixedV_eq_partialU hIU hs.2.1 hf hp
  have hφ0 := hmix0 φ (hs.2.2.2.2.1.of_le (by norm_cast; have := hs.1; omega))
  have hr0 := hmix0 r (hs.2.2.2.1.of_le (by norm_cast; have := hs.1; omega))
  obtain ⟨hB1,hB2,hB3,hB3u,hB4,hB5,hB6,hB7⟩ := hB u hu
  have hrpos : 0 < r (u,0) := (mul_pos (inv_pos.mpr hCp) hx).trans_le hB3.1
  have hrjets : ∀ i ≤ k+1, |jet r i| ≤ C_H*x*t^i := by
    intro i hi
    rw [mul_assoc,hscale]
    cases i with
    | zero => simpa only [jet,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one,abs_of_pos hrpos] using hB3.2
    | succ i =>
      by_cases hi0 : i = 0
      · subst i
        simp only [Nat.zero_add,Nat.cast_one,one_mul]
        change |partialV D r (u,0)| ≤ C_H*x^(β+1)
        rw [abs_of_pos ((mul_pos (inv_pos.mpr hCp) (Real.rpow_pos_of_pos hx _)).trans_le hB4.1)]
        exact hB4.2
      · exact hB5 (i+1) (by omega) (by omega)
  have hfjets : ∀ i : ℕ, 1 ≤ i → i ≤ k → |jet φ i| ≤ C_H*t^i := by
    intro i hi hik
    rw [hpow]
    exact hB2 i hi hik
  have hl : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hlSlice : ContDiffOn ℝ k (fun V => Real.log (Ω2 (u,V))) J :=
    hl.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hlap : ∀ i ≤ k, |jet Ω2 i| ≤ A*x^(β-1)*t^i := by
    intro i hi
    have hh := hExp J hJU (fun V => Real.log (Ω2 (u,V))) hlSlice 0
      (x^(β-1)) t h0 (by positivity) ht.le
      (by rw [Real.exp_log (hs.2.2.2.2.2.1 (u,0) hp)]; exact hB6.2)
      (by
        intro j hj hjk
        rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace j
          (hl.of_le (by exact_mod_cast hjk)) 0 h0,hpow]
        exact hB7 j hj hjk) i hi
    have he : EqOn (fun V => Real.exp (Real.log (Ω2 (u,V)))) (fun V => Ω2 (u,V)) J :=
      fun V hV => Real.exp_log (hs.2.2.2.2.2.1 (u,V) (htrace V hV))
    rw [iteratedDerivWithin_congr he h0,
      ← Bt233.iterate_partialV_trace hJU hs.2.1 htrace i
        (hs.2.2.1.of_le (by exact_mod_cast hi)) 0 h0] at hh
    exact hh
  have hmr : ∀ i ≤ k+1, |mix r i| ≤ R*t^i := by
    intro i hi
    cases i with
    | zero =>
      rw [hr0,pow_zero,mul_one]
      have hh : |partialU D r (u,0)| ≤ C_H := by
        rw [abs_of_neg (by change partialU (I ×ˢ J) r (u,0) < 0; linarith [hB3u.1,inv_pos.mpr hCp] : partialU D r (u,0) < 0)]
        exact hB3u.2
      exact hh.trans (by
        have hh' : 0 ≤ (|Λ|/2)*(2:ℝ)^k*A*C_H := by positivity
        dsimp [R]
        linarith)
    | succ n =>
      have hn : n ≤ k := by omega
      have hb := boundary_convolution_bound (n := n) (by positivity : 0 ≤ A*x^(β-1))
        (by positivity : 0 ≤ C_H*x) ht.le (jet Ω2) (jet r)
        (fun j hj => by simpa only [mul_assoc] using hlap j (hj.trans hn))
        (fun j hj => hrjets j (by omega))
      have hwt : x^(β-1)*x*t^n = t^(n+1) := by
        have he : x^(β-1)*x = t := by
          dsimp [t]
          calc
            _ = x^(β-1)*x^(1:ℝ) := by rw [Real.rpow_one]
            _ = x^((β-1)+1) := (Real.rpow_add hx _ _).symm
            _ = _ := by congr 1; ring
        rw [he,pow_succ]; ring
      have hb' : |Bnc04b.auxiliaryJetProduct n (jet Ω2) (jet r)| ≤
          (2:ℝ)^n*A*C_H*t^(n+1) := hb.trans_eq (by rw [← hwt]; ring)
      have he : mix r (n+1) = (Λ/2)*Bnc04b.auxiliaryJetProduct n (jet Ω2) (jet r) := (hEq u hu).1 n hn
      rw [he,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ |Λ|/2*((2:ℝ)^n*A*C_H*t^(n+1)) := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ ≤ R*t^(n+1) := by
          have hnk : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hn
          have hh : |Λ|/2*(2:ℝ)^n*A*C_H ≤ R := by
            dsimp [R]
            have hb'' := mul_le_mul_of_nonneg_right hnk (show 0 ≤ |Λ|/2*A*C_H by positivity)
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le (n+1))]
  have hmφ : ∀ i ≤ k, |mix φ i| ≤ (Q/x)*t^i := by
    apply hScalar x t hx ht (jet r) (mix r) (jet φ) (mix φ)
    · simpa only [jet,Function.iterate_zero_apply,div_eq_mul_inv,mul_comm] using hB3.1
    · intro i hi; exact hrjets i (by omega)
    · intro i hi; exact hmr i (by omega)
    · exact hfjets
    · rw [hφ0]
      simpa only [div_eq_mul_inv] using hB1
    · exact (hEq u hu).2.1
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (hmr i hi).trans (by rw [hpow]; gcongr)
  · intro j hj
    apply (hmφ j hj).trans
    calc
      _ = Q*x^((j:ℝ)*β-1) := by rw [← hscale']; ring
      _ ≤ _ := by gcongr
  · intro j hj hjk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hn : n ≤ k := by omega
    have hb := boundary_convolution_bound (n := n) (by positivity : 0 ≤ Q/x)
      (by positivity : 0 ≤ C_H*t) ht.le (mix φ) (fun i => jet φ (i+1))
      (fun i hi => hmφ i (by omega))
      (by intro i hi; simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hfjets (i+1) (by omega) (by omega))
    have hwt : x^(β-1)*t^n = t^(n+1)/x := by
      rw [hscale',hpow]
      rw [← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    have hb' : |Bnc04b.auxiliaryJetProduct n (mix φ) (fun i => jet φ (i+1))| ≤
        (2:ℝ)^k*Q*C_H*(t^(n+1)/x) := by
      apply hb.trans
      have hnk : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hn
      calc
        _ = (2:ℝ)^n*Q*C_H*(t^(n+1)/x) := by rw [pow_succ]; ring
        _ ≤ _ := by gcongr
    have hlap' : |jet Ω2 n| ≤ A*(t^(n+1)/x) := (hlap n hn).trans_eq (by rw [mul_assoc,hwt])
    have he : mix (fun p => Real.log (Ω2 p)) (n+1) =
        -Bnc04b.auxiliaryJetProduct n (mix φ) (fun i => jet φ (i+1))+(Λ/2)*jet Ω2 n := (hEq u hu).2.2 n hjk
    change |mix (fun p => Real.log (Ω2 p)) (n+1)| ≤ _
    rw [he]
    have hh := (abs_add_le
      (-Bnc04b.auxiliaryJetProduct n (mix φ) (fun i => jet φ (i+1))) ((Λ/2)*jet Ω2 n))
    rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    apply hh.trans
    have hpot := mul_le_mul_of_nonneg_left hlap' (by positivity : 0 ≤ |Λ|/2)
    have hsum : |Bnc04b.auxiliaryJetProduct n (mix φ) (fun i => jet φ (i+1))| +
        |Λ|/2*|jet Ω2 n| ≤ T*(t^(n+1)/x) := by dsimp [T]; nlinarith [hb',hpot]
    apply hsum.trans
    rw [hscale']
    gcongr

end CriticalCollapse.ExtOwnerD
