module

public import CriticalCollapse.Proofs.Gc229.FieldSecond

@[expose] public section

/-!
# CTX-GC(b), second bullet: the gauge term `(log Ψ′)″` of `∂²ω`

Source: L.698 (`ω = ω̄∘(Ψ×Ψ) + log Ψ′(u) + log Ψ′(v)`) and L.701
(proof step 4: "`(log Ψ′)″` in `∂²ω`, with β-seminorm `≤ C([Ψ‴]_β + |Ψ‴|)`"). With
`p₁ = Ψ′`, `p₂ = Ψ″`, `p₃ = Ψ‴` on `I`, `(log Ψ′)″ = (p₃p₁ − p₂p₂)/p₁²`.
-/

namespace CriticalCollapse.Gc229

open Set ZClass Gc226

/-- C3X-Z1, Lipschitz to Hölder on a set of diameter `≤ 1`:
`|x − y| ≤ |x − y|^β` for `0 ≤ β ≤ 1`. -/
theorem abs_le_rpow_of_le_one {d β : ℝ} (hd : |d| ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |d| ≤ |d| ^ β := by
  have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg d) hd hβ0 hβ1
  rwa [Real.rpow_one] at h

/-- Graph node CTX-GC(b) (step 4), the one-dimensional gauge factor
`(log Ψ′)″ = (Ψ‴Ψ′ − Ψ″Ψ″)/Ψ′²` on an interval of length `≤ 1`: if `2/K ≤ Ψ′ ≤ 2K`,
`|Ψ″| ≤ 2G`, `|Ψ‴| ≤ P₃`, `Ψ′` is `2G`-Lipschitz, `Ψ″` is `P₃`-Lipschitz and `[Ψ‴]_β ≤ H₃`, then
`|(log Ψ′)″| ≤ P₃K/2 + G²K²` and `[(log Ψ′)″]_β ≤ P₃K²G/2 + KH₃/2 + 2K³G³ + K²GP₃`. -/
theorem logDerivTwo_bounds {p1 p2 p3 : ℝ → ℝ} {I : Set ℝ} {K G P3 H3 β : ℝ}
    (hI : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ 1) (hK : 0 < K) (hG : 0 ≤ G) (hP3 : 0 ≤ P3)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hp1 : ∀ t ∈ I, 2/K ≤ p1 t ∧ p1 t ≤ 2*K) (hp2 : ∀ t ∈ I, |p2 t| ≤ 2*G)
    (hp3 : ∀ t ∈ I, |p3 t| ≤ P3)
    (hl1 : ∀ x ∈ I, ∀ y ∈ I, |p1 x - p1 y| ≤ 2*G*|x - y|)
    (hl2 : ∀ x ∈ I, ∀ y ∈ I, |p2 x - p2 y| ≤ P3*|x - y|)
    (hh3 : ∀ x ∈ I, ∀ y ∈ I, |p3 x - p3 y| ≤ H3*|x - y|^β) :
    (∀ t ∈ I, |(p3 t * p1 t - p2 t * p2 t) / (p1 t)^2| ≤ P3*K/2 + G^2*K^2) ∧
    ∀ x ∈ I, ∀ y ∈ I, |(p3 x * p1 x - p2 x * p2 x) / (p1 x)^2 - (p3 y * p1 y - p2 y * p2 y) / (p1 y)^2|
      ≤ (P3*K^2*G/2 + K*H3/2 + 2*K^3*G^3 + K^2*G*P3) * |x - y|^β := by
  have hpos : ∀ t ∈ I, 0 < p1 t := fun t ht => (by positivity : (0:ℝ) < 2/K).trans_le (hp1 t ht).1
  have hq : ∀ t ∈ I, |(p1 t)⁻¹| ≤ K/2 := by
    intro t ht
    rw [abs_inv, abs_of_pos (hpos t ht)]
    rw [inv_le_comm₀ (hpos t ht) (by positivity)]
    have := (hp1 t ht).1
    calc (K/2)⁻¹ = 2/K := by field_simp
      _ ≤ p1 t := this
  have hform : ∀ t ∈ I, (p3 t * p1 t - p2 t * p2 t) / (p1 t)^2 =
      p3 t * (p1 t)⁻¹ - (p2 t * p2 t) * ((p1 t)⁻¹ * (p1 t)⁻¹) := by
    intro t ht
    have := (hpos t ht).ne'
    field_simp
  have hql : ∀ x ∈ I, ∀ y ∈ I, |(p1 x)⁻¹ - (p1 y)⁻¹| ≤ (K^2*G/2) * |x - y|^β := by
    intro x hx y hy
    have e : (p1 x)⁻¹ - (p1 y)⁻¹ = (p1 y - p1 x) * ((p1 x)⁻¹ * (p1 y)⁻¹) := by
      have := (hpos x hx).ne'; have := (hpos y hy).ne'
      field_simp
    rw [e, abs_mul, abs_mul]
    have h1 : |p1 y - p1 x| ≤ 2*G*|x - y| := by rw [abs_sub_comm]; exact hl1 x hx y hy
    have h2 := mul_le_mul (hq x hx) (hq y hy) (abs_nonneg _) (by positivity)
    have h3 := abs_le_rpow_of_le_one (hI x hx y hy) hβ0 hβ1
    calc |p1 y - p1 x| * (|(p1 x)⁻¹| * |(p1 y)⁻¹|) ≤ (2*G*|x - y|) * (K/2 * (K/2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (2*G*|x - y|^β) * (K/2 * (K/2)) := by gcongr
      _ = (K^2*G/2) * |x - y|^β := by ring
  have hw : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ |x - y|^β := fun x _ y _ => Real.rpow_nonneg (abs_nonneg _) _
  have hl2' : ∀ x ∈ I, ∀ y ∈ I, |p2 x - p2 y| ≤ P3 * |x - y|^β := fun x hx y hy =>
    (hl2 x hx y hy).trans (mul_le_mul_of_nonneg_left (abs_le_rpow_of_le_one (hI x hx y hy) hβ0 hβ1) hP3)
  refine ⟨fun t ht => ?_, fun x hx y hy => ?_⟩
  · rw [hform t ht]
    have a1 := mul_le_mul (hp3 t ht) (hq t ht) (abs_nonneg _) hP3
    have a2 := mul_le_mul (hp2 t ht) (hp2 t ht) (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul (hq t ht) (hq t ht) (abs_nonneg _) (by positivity)
    have a4 := mul_le_mul a2 a3 (by positivity) (by positivity)
    have := abs_sub (p3 t * (p1 t)⁻¹) ((p2 t * p2 t) * ((p1 t)⁻¹ * (p1 t)⁻¹))
    rw [abs_mul, abs_mul, abs_mul, abs_mul] at this
    nlinarith
  · rw [hform x hx, hform y hy]
    have t1 := abs_mul_sub_le (hp3 x hx) (hq y hy) (hh3 x hx y hy) (hql x hx y hy) hP3 (by positivity)
    have t2 := abs_mul_sub_le (hp2 x hx) (hp2 y hy) (hl2' x hx y hy) (hl2' x hx y hy)
      (by positivity) (by positivity)
    have t3 := abs_mul_sub_le (hq x hx) (hq y hy) (hql x hx y hy) (hql x hx y hy)
      (by positivity) (by positivity)
    have s2 : |p2 x * p2 x| ≤ 4*G^2 := by
      rw [abs_mul]; nlinarith [hp2 x hx, abs_nonneg (p2 x)]
    have s3 : |(p1 y)⁻¹ * (p1 y)⁻¹| ≤ K^2/4 := by
      rw [abs_mul]; nlinarith [hq y hy, abs_nonneg ((p1 y)⁻¹)]
    have t4 := abs_mul_sub_le s2 s3 t2 t3 (by positivity) (by positivity)
    have := abs_sub_le (p3 x * (p1 x)⁻¹ - (p2 x * p2 x) * ((p1 x)⁻¹ * (p1 x)⁻¹))
      (p3 y * (p1 y)⁻¹ - (p2 y * p2 y) * ((p1 y)⁻¹ * (p1 y)⁻¹)) 0
    have e : p3 x * (p1 x)⁻¹ - p2 x * p2 x * ((p1 x)⁻¹ * (p1 x)⁻¹) -
        (p3 y * (p1 y)⁻¹ - p2 y * p2 y * ((p1 y)⁻¹ * (p1 y)⁻¹)) =
        (p3 x * (p1 x)⁻¹ - p3 y * (p1 y)⁻¹) -
          (p2 x * p2 x * ((p1 x)⁻¹ * (p1 x)⁻¹) - p2 y * p2 y * ((p1 y)⁻¹ * (p1 y)⁻¹)) := by ring
    rw [e]
    have k := abs_sub (p3 x * (p1 x)⁻¹ - p3 y * (p1 y)⁻¹)
      (p2 x * p2 x * ((p1 x)⁻¹ * (p1 x)⁻¹) - p2 y * p2 y * ((p1 y)⁻¹ * (p1 y)⁻¹))
    have hwx := hw x hx y hy
    have e1 : (P3 * (K^2*G/2) + K/2 * H3) * |x - y|^β + (4*G^2 * (K/2 * (K^2*G/2) + K/2 * (K^2*G/2)) +
        K^2/4 * (2*G * P3 + 2*G * P3)) * |x - y|^β =
        (P3*K^2*G/2 + K*H3/2 + 2*K^3*G^3 + K^2*G*P3) * |x - y|^β := by ring
    linarith

end CriticalCollapse.Gc229
