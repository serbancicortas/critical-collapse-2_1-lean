module

public import CriticalCollapse.Proofs.C3Fwd.DpreCore
public import CriticalCollapse.Proofs.C3Fwd.LapseSource

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-CONV, clause C4 (P52-GAPS L253, L258):
the pointwise DPRE, DTOP, DHO and lower/bootstrap rates imply the uniform
pure-V Cauchy bound and the first-mixed rate on the entire common
rectangle. No compact-endpoint constant enters either conclusion. -/
theorem p53gConv_uniform_normal_rates
    {k : ℕ} (hk : 2 ≤ k) {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {R L Φ O Hsrc Isrc : ℝ × ℝ → ℝ} {u V ε χ w η₁ η₂ η₄ B : ℝ}
    (hB : 1 ≤ B) (hε : 0 < ε) (hx : 0 < |u|) (hx1 : |u| ≤ 1)
    (hV : 0 ≤ V) (hV1 : V ≤ 1) (hw : 1 ≤ w) (hχ : χ ≤ w)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₄ : 0 ≤ η₄)
    (hBootstrap : ∀ i ≤ k-1,
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂))
    (hPreliminaryRates : ∀ i ≤ k-1,
      |((partialV D)^[i] R) (u,V)| ≤ B*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] O) (u,V)| ≤ B*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV I D i R (u,V)| ≤ B*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] Hsrc) (u,V)| ≤ B*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1))
    (hTopScalarRate : |((partialV D)^[k] Φ) (u,V)| ≤ B*ε^χ*V*|u|^((k:ℝ)*w+η₁))
    (hTopRates :
      |((partialV D)^[k] L) (u,V)| ≤ B*ε^χ*|u|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k+1] R) (u,V)| ≤ B*ε^χ*|u|^(((k:ℝ)+1)*w+1-χ) ∧
      |Isrc (u,V)| ≤ B*ε^χ*V*|u|^((k:ℝ)*w+η₁-1))
    (hLowRates : ∀ i ≤ k-1,
      |((partialV D)^[i] Φ) (u,V)| ≤ B*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))
    (hMixedRates : ∀ i ≤ k-1,
      |Cm232.mixedV I D i Φ (u,V)| ≤ B*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1)) :
    (∀ j ≤ k, ∀ m ≤ k+1,
      |((partialV D)^[j] Φ) (u,V)|+|((partialV D)^[j] L) (u,V)|+
        |((partialV D)^[m] R) (u,V)| ≤ (3*B)*ε^χ) ∧
    (∀ j ≤ k-1, |Cm232.mixedV I D j Φ (u,V)| ≤ B*ε^χ*|u|^(η₄-1)) := by
  have hB0 : 0 ≤ B := by linarith
  have hεχ : 0 ≤ ε^χ := Real.rpow_nonneg hε.le χ
  have hV32 : V^(3/2:ℝ) ≤ 1 := Real.rpow_le_one hV hV1 (by norm_num)
  have hpow (q : ℝ) (hq : 0 ≤ q) : |u|^q ≤ 1 := Real.rpow_le_one hx.le hx1 hq
  have hpowRel (p q : ℝ) (hpq : p ≤ q) : |u|^q ≤ |u|^p :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq
  have absorb (b g q : ℝ) (hb : 0 ≤ b) (hbB : b ≤ B) (hg : 0 ≤ g) (hg1 : g ≤ 1)
      (hq : 0 ≤ q) : b*ε^χ*g*|u|^q ≤ B*ε^χ := by
    calc
      _ ≤ B*ε^χ*1*1 := by gcongr; exact hpow q hq
      _ = _ := by ring
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hkw : 0 ≤ (k:ℝ)*w-χ := by nlinarith [show (1:ℝ) ≤ (k:ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
  have scalar (j : ℕ) (hj : j ≤ k) : |((partialV D)^[j] Φ) (u,V)| ≤ B*ε^χ := by
    by_cases htop : j=k
    · subst j
      exact hTopScalarRate.trans (absorb B V ((k:ℝ)*w+η₁) hB0 le_rfl hV hV1 (by positivity))
    · exact (hLowRates j (by omega)).trans
        (absorb B (V^(3/2:ℝ)) ((j:ℝ)*w+η₄) hB0 le_rfl (by positivity) hV32 (by positivity))
  have lapse (j : ℕ) (hj : j ≤ k) : |((partialV D)^[j] L) (u,V)| ≤ B*ε^χ := by
    by_cases htop : j=k
    · subst j
      have hp := hpow ((k:ℝ)*w-χ) hkw
      exact hTopRates.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (mul_nonneg hB0 hεχ))
    · exact ((hBootstrap j (by omega)).2).trans
        (by simpa only [one_mul] using absorb 1 V ((j:ℝ)*w+η₂) (by norm_num) hB hV hV1 (by positivity))
  have radius (m : ℕ) (hm : m ≤ k+1) : |((partialV D)^[m] R) (u,V)| ≤ B*ε^χ := by
    by_cases htop : m=k+1
    · subst m
      have hp := hpow (((k:ℝ)+1)*w+1-χ) (by nlinarith)
      exact hTopRates.2.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (mul_nonneg hB0 hεχ))
    · by_cases hmid : m=k
      · subst m
        have he : ((k-1:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k))
        have hh := (hBootstrap (k-1) le_rfl).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k),he] at hh
        exact hh.trans (by
          have hp := absorb 1 V ((k:ℝ)*w+1+η₁) (by norm_num) hB hV hV1 (by positivity)
          simpa only [one_mul] using hp)
      · have hh := (hPreliminaryRates m (by omega)).1
        exact hh.trans (absorb B (V^2) (((m:ℝ)+1)*w+1+η₁) hB0 le_rfl
          (sq_nonneg V) (by nlinarith) (by positivity))
  constructor
  · intro j hj m hm
    have hh := add_le_add (add_le_add (scalar j hj) (lapse j hj)) (radius m hm)
    convert hh using 1 <;> ring
  · intro j hj
    have hp := hpowRel (η₄-1) ((j:ℝ)*w+η₄-1) (by nlinarith [show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j])
    exact (hMixedRates j hj).trans (by
      calc
        _ ≤ B*ε^χ*1*|u|^(η₄-1) := by gcongr
        _ = _ := by ring)

end CriticalCollapse.C3Fwd
