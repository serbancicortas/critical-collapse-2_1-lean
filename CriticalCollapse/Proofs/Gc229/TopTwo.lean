module

public import CriticalCollapse.Proofs.Gc229.RadiusThird

@[expose] public section

/-!
# CTX-GC(b), second bullet: `top₂ ≤ C(K)(1 + T^cn + Z₂^cn + |Ψ‴| + [Ψ‴]_β)`

Source: L.688 (statement (b), second bullet), L.698-701 (proof).
Carriers: the `CtxGs187.modelTopTwo` (`top₂` of the model fields on the closed model
triangle, `(ρ,t)` within-domain derivatives, the L.69 pointwise-maximum convention),
`Ctx202.topCn` (`T^cn`), `Ctx202.zTwoCn` (extended `Z₂^cn`), `ZClass.supNorm1` (`|Ψ‴|` on
`[u₁,u₁+ℓ]`) and `ZClass.holderSemi1` (`[Ψ‴]_β`). The summands are `Gc229.phiSecond_core`,
`Gc229.omegaSecond_core` and `Gc229.radiusThird_core`; every bound is affine in
`(T^cn, Z₂^cn, |Ψ‴|, [Ψ‴]_β)` with coefficients depending only on `(K,a,|Λ|,α)`.
-/

namespace CriticalCollapse.Gc229

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO CextO2 BdBondi Loc4 Loc4b DoubleNull
  Gc217 Gc226
open scoped ENNReal

/-- (`top₂`), assembly: if every second partial of `φ` has sup `≤ b₀^φ` and
`⟨·⟩ ≤ b₁^φ`, every second partial of `ω` has sup `≤ b₀^ω` and `[·]_β ≤ b₁^ω`, and every third
partial of `r` has sup `≤ b₀^r` and `[·]_β ≤ b₁^r` on `S`, then
`top₂ ≤ b₀^φ + b₀^ω + b₀^r + b₁^φ + b₁^ω + b₁^r`. -/
theorem topTwo_le_of_parts {α : ℝ} {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    {f0 w0 r0 f1 w1 r1 : ℝ} (hf0 : 0 ≤ f0) (hw0 : 0 ≤ w0) (hr0 : 0 ≤ r0) (hf1 : 0 ≤ f1) (hw1 : 0 ≤ w1) (hr1 : 0 ≤ r1)
    (F0 : ∀ aa bb : Bool, ∀ x ∈ S, |pd S aa (pd S bb φ) x| ≤ f0)
    (F1 : ∀ aa bb : Bool, zSemi α S (pd S aa (pd S bb φ)) ≤ ENNReal.ofReal f1)
    (W0 : ∀ aa bb : Bool, ∀ x ∈ S, |pd S aa (pd S bb ω) x| ≤ w0)
    (W1 : ∀ aa bb : Bool, holderSemi (α-1/2) S (pd S aa (pd S bb ω)) ≤ ENNReal.ofReal w1)
    (R0 : ∀ cc aa bb : Bool, ∀ x ∈ S, |pd S cc (pd S aa (pd S bb r)) x| ≤ r0)
    (R1 : ∀ cc aa bb : Bool, holderSemi (α-1/2) S (pd S cc (pd S aa (pd S bb r))) ≤
      ENNReal.ofReal r1) :
    topTwo α S ω r φ ≤ ENNReal.ofReal (f0 + w0 + r0 + f1 + w1 + r1) := by
  have hsup : supNorm S (fun p => maxAbsPartials (secondPartials S φ) p +
      maxAbsPartials (secondPartials S ω) p + maxAbsPartials (thirdPartials S r) p) ≤
      ENNReal.ofReal (f0 + w0 + r0) := by
    apply supNorm_le_ofReal
    intro x hx
    have m1 : maxAbsPartials (secondPartials S φ) x ≤ f0 := by
      refine Finset.sup'_le _ _ (fun i _ => ?_)
      fin_cases i
      · exact F0 true true x hx
      · exact F0 true false x hx
      · exact F0 false false x hx
    have m2 : maxAbsPartials (secondPartials S ω) x ≤ w0 := by
      refine Finset.sup'_le _ _ (fun i _ => ?_)
      fin_cases i
      · exact W0 true true x hx
      · exact W0 true false x hx
      · exact W0 false false x hx
    have m3 : maxAbsPartials (thirdPartials S r) x ≤ r0 := by
      refine Finset.sup'_le _ _ (fun i _ => ?_)
      fin_cases i
      · exact R0 true true true x hx
      · exact R0 true true false x hx
      · exact R0 true false false x hx
      · exact R0 false false false x hx
    have n1 : 0 ≤ maxAbsPartials (secondPartials S φ) x :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i => |secondPartials S φ i x|) (Finset.mem_univ 0))
    have n2 : 0 ≤ maxAbsPartials (secondPartials S ω) x :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i => |secondPartials S ω i x|) (Finset.mem_univ 0))
    have n3 : 0 ≤ maxAbsPartials (thirdPartials S r) x :=
      (abs_nonneg _).trans (Finset.le_sup' (fun i => |thirdPartials S r i x|) (Finset.mem_univ 0))
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hz : (⨆ i : Fin 3, zSemi α S (secondPartials S φ i)) ≤ ENNReal.ofReal f1 := by
    refine iSup_le fun i => ?_
    fin_cases i
    · exact F1 true true
    · exact F1 true false
    · exact F1 false false
  have hw : (⨆ i : Fin 3, holderSemi (α - 1 / 2) S (secondPartials S ω i)) ≤ ENNReal.ofReal w1 := by
    refine iSup_le fun i => ?_
    fin_cases i
    · exact W1 true true
    · exact W1 true false
    · exact W1 false false
  have hrr : (⨆ i : Fin 4, holderSemi (α - 1 / 2) S (thirdPartials S r i)) ≤ ENNReal.ofReal r1 := by
    refine iSup_le fun i => ?_
    fin_cases i
    · exact R1 true true true
    · exact R1 true true false
    · exact R1 true false false
    · exact R1 false false false
  have h0 : 0 ≤ f0 + w0 + r0 := by positivity
  unfold topTwo
  calc _ ≤ ENNReal.ofReal (f0 + w0 + r0) + ENNReal.ofReal f1 + ENNReal.ofReal w1 +
        ENNReal.ofReal r1 := add_le_add (add_le_add (add_le_add hsup hz) hw) hrr
    _ = ENNReal.ofReal (f0 + w0 + r0 + f1 + w1 + r1) := by
        rw [← ENNReal.ofReal_add h0 hf1, ← ENNReal.ofReal_add (by positivity) hw1,
          ← ENNReal.ofReal_add (by positivity) hr1]

/--, arithmetic: the explicit summand bound `phi0` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_phi0 {K G κ T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*(2*(2*K)^2*1 + κ*(2*G))) :
    2*(2*(2*K)^2*T + κ*(2*G)) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*(2*(2*K)^2*T + κ*(2*G)) ≤ 2*(2*(2*K)^2*X + κ*(2*G)) := by gcongr
  have hQ : 2*(2*(2*K)^2*X + κ*(2*G)) = 2*(2*(2*K)^2*0 + κ*(2*G)) + ((2*(2*(2*K)^2*1 + κ*(2*G))) - (2*(2*(2*K)^2*0 + κ*(2*G)))) * X := by ring
  have hQ0 : 0 ≤ 2*(2*(2*K)^2*0 + κ*(2*G)) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic: the explicit summand bound `om0` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_om0 {K G κ T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*(2*(2*K)^2*1 + κ*(2*G)) + 2*(1*K/2 + G^2*K^2)) :
    2*(2*(2*K)^2*T + κ*(2*G)) + 2*(P*K/2 + G^2*K^2) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*(2*(2*K)^2*T + κ*(2*G)) + 2*(P*K/2 + G^2*K^2) ≤ 2*(2*(2*K)^2*X + κ*(2*G)) + 2*(X*K/2 + G^2*K^2) := by gcongr
  have hQ : 2*(2*(2*K)^2*X + κ*(2*G)) + 2*(X*K/2 + G^2*K^2) = 2*(2*(2*K)^2*0 + κ*(2*G)) + 2*(0*K/2 + G^2*K^2) + ((2*(2*(2*K)^2*1 + κ*(2*G)) + 2*(1*K/2 + G^2*K^2)) - (2*(2*(2*K)^2*0 + κ*(2*G)) + 2*(0*K/2 + G^2*K^2))) * X := by ring
  have hQ0 : 0 ≤ 2*(2*(2*K)^2*0 + κ*(2*G)) + 2*(0*K/2 + G^2*K^2) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic: the explicit summand bound `r0` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_r0 {K G κ T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*(2*K*(2*(2*(2*K)^2*1 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*1 + 2*G*(2*((2*K)*κ))))) :
    2*(2*K*(2*(2*(2*K)^2*T + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*P + 2*G*(2*((2*K)*κ)))) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*(2*K*(2*(2*(2*K)^2*T + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*P + 2*G*(2*((2*K)*κ)))) ≤ 2*(2*K*(2*(2*(2*K)^2*X + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*X + 2*G*(2*((2*K)*κ)))) := by gcongr
  have hQ : 2*(2*K*(2*(2*(2*K)^2*X + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*X + 2*G*(2*((2*K)*κ)))) = 2*(2*K*(2*(2*(2*K)^2*0 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*0 + 2*G*(2*((2*K)*κ)))) + ((2*(2*K*(2*(2*(2*K)^2*1 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*1 + 2*G*(2*((2*K)*κ))))) - (2*(2*K*(2*(2*(2*K)^2*0 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*0 + 2*G*(2*((2*K)*κ)))))) * X := by ring
  have hQ0 : 0 ≤ 2*(2*K*(2*(2*(2*K)^2*0 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*0 + 2*G*(2*((2*K)*κ)))) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic: the explicit summand bound `phi1` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_phi1 {K G κ Cc T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hCc : 0 ≤ Cc) (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) :
    2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G))) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G))) ≤ 2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G))) := by gcongr
  have hQ : 2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G))) = 2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))) + ((2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) - (2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))))) * X := by ring
  have hQ0 : 0 ≤ 2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic: the explicit summand bound `om1` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_om1 {K G κ Cc T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hCc : 0 ≤ Cc) (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))) + 4*(1*K^2*G/2 + K*1/2 + 2*K^3*G^3 + K^2*G*1)) :
    2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G))) + 4*(P*K^2*G/2 + K*H/2 + 2*K^3*G^3 + K^2*G*P) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G))) + 4*(P*K^2*G/2 + K*H/2 + 2*K^3*G^3 + K^2*G*P) ≤ 2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G))) + 4*(X*K^2*G/2 + K*X/2 + 2*K^3*G^3 + K^2*G*X) := by gcongr
  have hQ : 2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G))) + 4*(X*K^2*G/2 + K*X/2 + 2*K^3*G^3 + K^2*G*X) = 2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))) + 4*(0*K^2*G/2 + K*0/2 + 2*K^3*G^3 + K^2*G*0) + ((2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))) + 4*(1*K^2*G/2 + K*1/2 + 2*K^3*G^3 + K^2*G*1)) - (2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))) + 4*(0*K^2*G/2 + K*0/2 + 2*K^3*G^3 + K^2*G*0))) * X := by ring
  have hQ0 : 0 ≤ 2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G))) + 4*(0*K^2*G/2 + K*0/2 + 2*K^3*G^3 + K^2*G*0) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic: the explicit summand bound `r1` of `top₂` is affine in
`(T, Z, P, H)` with nonnegative coefficients, hence at most its value at `1` times `1 + T + Z + P + H`. -/
theorem topTwo_arith_r1 {K G κ Cc T Z P H c : ℝ} (hK : 0 < K) (hG : 0 ≤ G) (hκ : 0 ≤ κ)
    (hCc : 0 ≤ Cc) (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H) (hc : c = 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) + (2*(2*(2*K)^2*1 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*1) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ))) + ((κ*(2*1) + 1*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ)) + 2*((2*K)*κ)*(8*1))))) :
    2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G)))) + (2*(2*(2*K)^2*T + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*P) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ))) + ((κ*(2*H) + P*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ)) + 2*((2*K)*κ)*(8*P)))) ≤ c * (1 + T + Z + P + H) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 1 + T + Z + P + H := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hZX : Z ≤ X := by linarith
  have hPX : P ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have h1 : 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G)))) + (2*(2*(2*K)^2*T + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*P) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ))) + ((κ*(2*H) + P*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ)) + 2*((2*K)*κ)*(8*P)))) ≤ 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G)))) + (2*(2*(2*K)^2*X + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*X) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*X) + 16*G*κ))) + ((κ*(2*X) + X*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*X) + 16*G*κ)) + 2*((2*K)*κ)*(8*X)))) := by gcongr
  have hQ : 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*X) + 16*G*X) + 2*(2*K)*(16*G)*X + (κ*(8*X) + 8*Real.sqrt 2*K*X*(2*G)))) + (2*(2*(2*K)^2*X + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*X) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*X) + 16*G*κ))) + ((κ*(2*X) + X*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*X) + 16*G*κ)) + 2*((2*K)*κ)*(8*X)))) = 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G)))) + (2*(2*(2*K)^2*0 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*0) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ))) + ((κ*(2*0) + 0*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ)) + 2*((2*K)*κ)*(8*0)))) + ((2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) + (2*(2*(2*K)^2*1 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*1) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ))) + ((κ*(2*1) + 1*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ)) + 2*((2*K)*κ)*(8*1))))) - (2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G)))) + (2*(2*(2*K)^2*0 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*0) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ))) + ((κ*(2*0) + 0*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ)) + 2*((2*K)*κ)*(8*0)))))) * X := by ring
  have hQ0 : 0 ≤ 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*0) + 16*G*0) + 2*(2*K)*(16*G)*0 + (κ*(8*0) + 8*Real.sqrt 2*K*0*(2*G)))) + (2*(2*(2*K)^2*0 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*0) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ))) + ((κ*(2*0) + 0*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*0) + 16*G*κ)) + 2*((2*K)*κ)*(8*0)))) := by positivity
  rw [← hXdef, hc]
  rw [hQ] at h1
  nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hX1)]

/--, arithmetic of the second bullet of CTX-GC(b): the sum of the six explicit
summand bounds of `phiSecond_core`, `omegaSecond_core`, `radiusThird_core` is at most
`(c₁ + … + c₆ + 1)(1 + T + Z + P + H)`, `cᵢ` the summands at `T = Z = P = H = 1`. -/
theorem topTwo_arith {K G κ Cc T Z P H c1 c2 c3 c4 c5 c6 : ℝ} (hK : 0 < K) (hG : 0 ≤ G)
    (hκ : 0 ≤ κ) (hCc : 0 ≤ Cc) (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (h1 : c1 = 2*(2*(2*K)^2*1 + κ*(2*G))) (h2 : c2 = 2*(2*(2*K)^2*1 + κ*(2*G)) + 2*(1*K/2 + G^2*K^2))
    (h3 : c3 = 2*(2*K*(2*(2*(2*K)^2*1 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*1 + 2*G*(2*((2*K)*κ))))) (h4 : c4 = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))))
    (h5 : c5 = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))) + 4*(1*K^2*G/2 + K*1/2 + 2*K^3*G^3 + K^2*G*1)) (h6 : c6 = 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) + (2*(2*(2*K)^2*1 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*1) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ))) + ((κ*(2*1) + 1*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ)) + 2*((2*K)*κ)*(8*1))))) :
    (2*(2*(2*K)^2*T + κ*(2*G))) + (2*(2*(2*K)^2*T + κ*(2*G)) + 2*(P*K/2 + G^2*K^2)) + (2*(2*K*(2*(2*(2*K)^2*T + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*P + 2*G*(2*((2*K)*κ))))) + (2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G)))) + (2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G))) + 4*(P*K^2*G/2 + K*H/2 + 2*K^3*G^3 + K^2*G*P)) + (2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*Z) + 16*G*T) + 2*(2*K)*(16*G)*T + (κ*(8*P) + 8*Real.sqrt 2*K*T*(2*G)))) + (2*(2*(2*K)^2*T + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*P) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ))) + ((κ*(2*H) + P*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*T) + 16*G*κ)) + 2*((2*K)*κ)*(8*P))))) ≤ (c1 + c2 + c3 + c4 + c5 + c6 + 1) * (1 + T + Z + P + H) := by
  have k1 := topTwo_arith_phi0 hK hG hκ hT hZ hP hH h1
  have k2 := topTwo_arith_om0 hK hG hκ hT hZ hP hH h2
  have k3 := topTwo_arith_r0 hK hG hκ hT hZ hP hH h3
  have k4 := topTwo_arith_phi1 hK hG hκ hCc hT hZ hP hH h4
  have k5 := topTwo_arith_om1 hK hG hκ hCc hT hZ hP hH h5
  have k6 := topTwo_arith_r1 hK hG hκ hCc hT hZ hP hH h6
  have e : (c1 + c2 + c3 + c4 + c5 + c6 + 1) * (1 + T + Z + P + H) =
      c1 * (1 + T + Z + P + H) + c2 * (1 + T + Z + P + H) + c3 * (1 + T + Z + P + H) +
      c4 * (1 + T + Z + P + H) + c5 * (1 + T + Z + P + H) + c6 * (1 + T + Z + P + H) +
      (1 + T + Z + P + H) := by ring
  rw [e]
  linarith

/-- Graph node CTX-GC, clause (b), second bullet: there is `C > 0`
depending only on `(K,a,|Λ|,α)` (fixed before `Λ`, the fields and the triangle) such that in the
§2.7 model-gauge setting (development, `Λ < 0`, `0 ≤ a`, (K) on the region), for every centre
triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region,
`top₂ ≤ C(1 + T^cn + Z₂^cn + |Ψ‴| + [Ψ‴]_β)` (centre-normalised → model). Extended norms, no
finiteness premise; all derivatives within their closed domains. -/
theorem ctxGc_b_topTwo (K a L α : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal (topCn Ω r φ u₁ ℓ) + zTwoCn α Ω r φ u₁ ℓ +
          supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = |geometryBound K a L| := ⟨_, rfl⟩
  have hG : 0 ≤ G := by rw [hGdef]; exact abs_nonneg _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (2*K)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈8*K^2⌉₊ + 1 := ⟨_, rfl⟩
  have hNc : 2 ≤ c^2*(N:ℝ) := by
    have h1 : 8*K^2 ≤ (N:ℝ) := by
      rw [hNdef]; push_cast; linarith [Nat.le_ceil (8*K^2)]
    have h2 : c^2*(8*K^2) = 2 := by rw [hcdef]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    linarith
  obtain ⟨Cc, hCcdef⟩ : ∃ Cc : ℝ, Cc = (c⁻¹)^(α-1/2) + Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α :=
    ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCcdef]; positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = kappaWitness K G L := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκdef, kappaWitness]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = 2*(2*(2*K)^2*1 + κ*(2*G)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x : ℝ, x = 2*(2*(2*K)^2*1 + κ*(2*G)) + 2*(1*K/2 + G^2*K^2) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ x : ℝ, x = 2*(2*K*(2*(2*(2*K)^2*1 + κ*(2*G))) + 2*((2*K)*κ)*(2*G) + (κ*1 + 2*G*(2*((2*K)*κ)))) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ x : ℝ, x = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))) := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ x : ℝ, x = 2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G))) + 4*(1*K^2*G/2 + K*1/2 + 2*K^3*G^3 + K^2*G*1) := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ x : ℝ, x = 2*((2*K*(2*(2*(2*K)*((2*K)*(Cc*1) + 16*G*1) + 2*(2*K)*(16*G)*1 + (κ*(8*1) + 8*Real.sqrt 2*K*1*(2*G)))) + (2*(2*(2*K)^2*1 + κ*(2*G)))*(16*G)) + (2*((2*K)*κ)*(8*1) + 2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ))) + ((κ*(2*1) + 1*(8*Real.sqrt 2*K*κ)) + (2*G*(2*((2*K)*(8*Real.sqrt 2*K*1) + 16*G*κ)) + 2*((2*K)*κ)*(8*1)))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c1 + c2 + c3 + c4 + c5 + c6 := by
    rw [hc1, hc2, hc3, hc4, hc5, hc6]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = c1 + c2 + c3 + c4 + c5 + c6 + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; linarith
  refine ⟨C, hC, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  subst hL
  have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hZ : zTwoCn α Ω r φ u₁ ℓ = ⊤
  · rw [hZ]; simp [ENNReal.mul_top hCne]
  by_cases hP3 : supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hP3]; simp [ENNReal.mul_top hCne]
  by_cases hH3 : holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) = ⊤
  · rw [hH3]; simp [ENNReal.mul_top hCne]
  have hφ := fun aa bb => phiSecond_core hK ha hα hα1 hGdef hcdef hNc hΛ hdev hb hℓ hℓ1 hsub hZ hP3 aa bb
  have hω := fun aa bb => omegaSecond_core hK ha hα hα1 hGdef hcdef hNc hΛ hdev hb hℓ hℓ1 hsub hZ hP3
    hH3 aa bb
  have hr := fun cc aa bb => radiusThird_core hK ha hα hα1 hGdef hcdef hNc hΛ hdev hb hℓ hℓ1 hsub hZ
    hP3 hH3 cc aa bb
  dsimp only at hφ hω hr
  rw [← hκdef, ← hCcdef] at hφ hω hr
  have hTc0 : 0 ≤ topCn Ω r φ u₁ ℓ := Loc4Tame157.topTripleNorm_nonneg 2 _ _
  have hZ20 : 0 ≤ (zTwoCn α Ω r φ u₁ ℓ).toReal := ENNReal.toReal_nonneg
  have hP30 : 0 ≤ (supNorm1 (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal := ENNReal.toReal_nonneg
  have hH30 : 0 ≤ (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal := ENNReal.toReal_nonneg
  have hA := topTwo_le_of_parts (α := α) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (fun aa bb => (hφ aa bb).1) (fun aa bb => (hφ aa bb).2) (fun aa bb => (hω aa bb).1)
    (fun aa bb => (hω aa bb).2) (fun cc aa bb => (hr cc aa bb).1) (fun cc aa bb => (hr cc aa bb).2)
  have hB := topTwo_arith hK hG hκ0 hCc0 hTc0 hZ20 hP30 hH30 hc1 hc2 hc3 hc4 hc5 hc6
  rw [← hCdef] at hB
  have hRHS : ENNReal.ofReal C * (1 + ENNReal.ofReal (topCn Ω r φ u₁ ℓ) + zTwoCn α Ω r φ u₁ ℓ +
      supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
      holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))))
      = ENNReal.ofReal (C * (1 + topCn Ω r φ u₁ ℓ + (zTwoCn α Ω r φ u₁ ℓ).toReal +
        (supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal +
        (holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))).toReal)) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) hH30,
      ENNReal.ofReal_add (by positivity) hP30, ENNReal.ofReal_add (by positivity) hZ20,
      ENNReal.ofReal_add zero_le_one hTc0, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hZ, ENNReal.ofReal_toReal hP3, ENNReal.ofReal_toReal hH3]
  rw [hRHS]
  exact hA.trans (ENNReal.ofReal_le_ofReal hB)

end CriticalCollapse.Gc229
